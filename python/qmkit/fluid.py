"""A flat quantum fluid: its energies by scale, its vortices, the flow of energy between scales, and a loop that acts on its sound (spec/api.md, `fluid`)."""

import math
from collections import deque
from numbers import Real

import numpy as np

from ._check import count_of, positive, scaled_product
from .condensate import _bisect as bisect
from .grid2d import Grid2D

_CORE = 1 / 0.8249**2  # n = r²/(r² + _CORE·ξ²) has the right slope in the middle of a vortex (Bradley and Anderson, PRX 2, 041001)
_THIN = 1e-3  # the least density, as a share of the usual one, that a smooth flow is worked out with


def flat(a, omega, m=1.0, hbar=1.0):
    positive(a=a, omega=omega, m=m, hbar=hbar)
    thickness = math.sqrt(hbar / (m * omega))
    strength = math.sqrt(8 * math.pi) * a / thickness
    return {"thickness": thickness, "strength": strength, "g": strength * hbar**2 / m}


def vortex_pair(x1, y1, x2, y2, circulation, t):
    """Two equal signed circulations in the open plane. Positive circulation turns anticlockwise."""
    args = (x1, y1, x2, y2, circulation, t)
    if not all(isinstance(v, Real) and not isinstance(v, (bool, np.bool_)) and math.isfinite(v) for v in args):
        raise ValueError("a vortex pair needs six finite real numbers")
    x1, y1, x2, y2, circulation, t = map(float, args)
    dx, dy = x1 - x2, y1 - y2
    distance = math.hypot(dx, dy)
    if not 0 < distance < math.inf:
        raise ValueError("the vortex separation must be finite and positive")
    # Form the turn independently. Even when omega rounds to zero, omega*t can matter.
    omega = scaled_product((circulation,), (math.pi, distance, distance))
    scale = (math.tau, distance, distance)
    half = scaled_product((circulation, t), scale)
    s, c = math.sin(half), math.cos(half)
    # Rotate the separation by half the turn to form the chord. A subnormal
    # half-angle can still move a distant vortex by a measurable amount.
    if abs(half) < np.finfo(float).tiny:
        u, v = (scaled_product((circulation, t, z), scale) for z in (dx, dy))
    else:
        u, v = s * dx, s * dy
    x, y = -s * u - c * v, c * u - s * v
    x1, y1, x2, y2 = x1 + x, y1 + y, x2 - x, y2 - y
    if not all(map(math.isfinite, (x1, y1, x2, y2))):
        raise ValueError("a vortex position is outside the finite range")
    return dict(x1=x1, y1=y1, x2=x2, y2=y2, distance=distance, omega=omega)


def damped_mode(omega, rate, q, p, dt, steps):
    """One linear sound mode, q' = ωp and p' = −ωq − 2Γp. Return q, p and the energy lost to damping."""
    if not all(isinstance(v, Real) and not isinstance(v, (bool, np.bool_)) and math.isfinite(v) for v in (omega, rate, q, p, dt, steps)):
        raise ValueError("a damped mode needs six finite real numbers")
    if omega < 0 or rate < 0 or dt <= 0:
        raise ValueError("a damped mode needs finite inputs, non-negative omega and rate and positive dt")
    count_of(0, 1_000_000, steps=steps)
    omega, rate, q, p, dt = map(float, (omega, rate, q, p, dt))
    turn, drag = omega * dt, rate * dt
    a, twice = turn / 2, 2 * drag
    d = 1 + drag + a * a
    if not math.isfinite(d) or not math.isfinite(twice):
        raise ValueError("dt is too large for this mode")
    loss = 0.0
    for _ in range(int(steps)):
        mid = (p - a * q) / d
        q += turn * mid
        p = 2 * mid - p
        loss += twice * mid * mid
    if not all(map(math.isfinite, (q, p, loss))):
        raise ValueError("the mode or its loss is too large")
    return {"q": q, "p": p, "loss": loss}


def _middle(grid):
    return tuple(float(g.x[0]) + g.length / 2 for g in (grid.gx, grid.gy))


def box(grid, side, height, edge=1.0):
    positive(side=side, edge=edge)
    x, y = (np.abs(v - c) for v, c in zip((grid.x, grid.y), _middle(grid)))
    return height / 2 * (1 + np.tanh((np.maximum.outer(x, y) - side / 2) / edge))


def likeness(vortices):
    if len(vortices) < 2:
        return 0.5
    x, y, sign = (np.array([v[name] for v in vortices], dtype=float) for name in ("x", "y", "sign"))
    far = np.subtract.outer(x, x) ** 2 + np.subtract.outer(y, y) ** 2
    np.fill_diagonal(far, np.inf)
    return float(np.mean(sign[np.argmin(far, axis=1)] == sign))


def next_gap(short, long, prefer_long):
    """Spend one remaining observation interval. A gap of zero ends the block."""
    if any(not isinstance(n, (int, np.integer)) or isinstance(n, bool) or not 0 <= n < 2**32 for n in (short, long)):
        raise ValueError("gap counts must be unsigned 32-bit integers")
    if not isinstance(prefer_long, (bool, np.bool_)):
        raise ValueError("prefer_long must be a boolean")
    short, long = int(short), int(long)
    if long and (prefer_long or not short):
        return dict(gap=2, short=short, long=long - 1)
    if short:
        return dict(gap=1, short=short - 1, long=long)
    return dict(gap=0, short=0, long=0)


# Bits of a vertex index are x, y and time. Walk each face as seen from outside.
_FACES = ((0, 4, 6, 2), (1, 3, 7, 5), (0, 1, 5, 4), (2, 6, 7, 3), (0, 2, 3, 1), (4, 5, 7, 6))


def worldlines(phases, shape, periodic=False):
    """Trace oriented vortex paths over a stack of phase images, x varying fastest.

    Give principal phases in radians, marking undefined vertices with NaN.
    Paths visit face centres in grid units. Multi-crossings and half-turns
    interrupt them. No connection is inferred through a masked cell.
    """
    if np.shape(shape) != (3,) or any(isinstance(n, bool) or not isinstance(n, (int, np.integer)) or n < 2 for n in shape):
        raise ValueError("shape needs three integer lengths of at least two")
    if not isinstance(periodic, (bool, np.bool_)):
        raise ValueError("periodic must be a boolean")
    nx, ny, nt = map(int, shape)
    if periodic and min(nx, ny) < 3:
        raise ValueError("a periodic plane needs at least three points per axis")
    data = np.asarray(phases)
    if data.shape != (nx*ny*nt,) or data.dtype.kind not in "iuf":
        raise ValueError("phases must be a flat array of real numbers")
    data = data.astype(float, copy=False)
    if np.any(np.abs(data) > math.pi):
        raise ValueError("give one flat array of principal phases in radians or NaN")
    data = data.reshape(nt, ny, nx)
    edges, incoming, ambiguous, masked = {}, set(), [], []

    def centre(x, y, t, face):
        p = [x+.5, y+.5, t+.5]
        axis, side = divmod(face, 2)
        p[axis] += side-.5
        if periodic and axis < 2:
            p[axis] %= (nx, ny)[axis]
        return tuple(p)

    # Keep only two adjacent planes of working storage. Cancellation of
    # the raw differences leaves the integer branch corrections alone.
    for t in range(nt-1):
        slab = data[t:t+2]
        if periodic:
            slab = np.pad(slab, ((0, 0), (0, 1), (0, 1)), mode="wrap")
        v = [plane[j:j+slab.shape[1]-1, i:i+slab.shape[2]-1] for plane in slab for j in range(2) for i in range(2)]
        hidden = np.logical_or.reduce([np.isnan(a) for a in v])
        unsure = np.zeros_like(hidden)
        winding = np.zeros((6, *hidden.shape), dtype=np.int8)
        for k, face in enumerate(_FACES):
            for a, b in zip(face, face[1:] + face[:1]):
                d = v[b] - v[a]
                unsure |= np.abs(np.abs(d)-math.pi) <= 1e-12
                winding[k] += d < -math.pi
                winding[k] -= d > math.pi
        count = np.count_nonzero(winding, axis=0)
        for y, x in zip(*np.nonzero(hidden | unsure | (count > 0))):
            cell = (int(x), int(y), t)
            if hidden[y, x]:
                masked.append(list(cell))
            elif unsure[y, x] or count[y, x] != 2:
                ambiguous.append(list(cell))
            else:
                flux = winding[:, y, x]
                start, end = centre(*cell, int(flux.argmin())), centre(*cell, int(flux.argmax()))
                edges[start] = end
                incoming.add(end)

    paths = []
    for loop in (False, True):
        for point in list(edges):
            if point not in edges or (not loop and point in incoming):
                continue
            path = [list(point)]
            while point in edges:
                point = edges.pop(point)
                path.append(list(point))
            paths.append(path)
    return dict(paths=paths, ambiguous=ambiguous, masked=masked)


def link(before, after, reach, period=None):
    """Link two lists from vortices(). Keep only sole candidates in both directions and count all candidates at each end."""
    return _match(before, after, reach, period, nearest=False)


def nearest(before, after, reach, period=None):
    """Keep only mutual, uniquely nearest candidates. Counts include every candidate within reach."""
    return _match(before, after, reach, period, nearest=True)


def _match(before, after, reach, period, nearest):
    if not 0 < reach < math.inf:
        raise ValueError("reach must be finite and positive")
    if period is not None and (np.shape(period) != (2,) or not all(2 * reach < length < math.inf for length in period)):
        raise ValueError("period needs two finite lengths above twice the reach")

    def columns(frame):
        x, y, sign = (np.array([v[name] for v in frame], dtype=float) for name in ("x", "y", "sign"))
        if not np.all(np.isfinite(x) & np.isfinite(y) & (np.abs(sign) == 1)):
            raise ValueError("each vortex needs finite coordinates and sign 1 or -1")
        return x, y, sign

    def step(d, axis):
        if period is None:
            return d
        length = period[axis]
        r = np.fmod(d, length)
        return np.where(np.abs(r) > length / 2, r - np.copysign(length, r), r)

    x, y, sign = columns(after)
    left, right, choices = [], np.zeros(len(after), dtype=int), []
    if nearest:
        best_band = np.full(len(after), 2, dtype=np.int8)
        best = np.full(len(after), np.inf)
        owner = np.full(len(after), -1)
    for i, (a, b, s) in enumerate(zip(*columns(before))):
        dx, dy = step(x - a, 0), step(y - b, 1)
        # Compare (range, square) so rounding a root cannot merge two ranks.
        # A fixed binary scale in each extreme range preserves grid ties.
        with np.errstate(over="ignore", under="ignore"):
            square = dx * dx + dy * dy
            band = np.where(square < np.finfo(float).tiny, -1, np.isinf(square).astype(np.int8))
            scaled = band != 0
            if scaled.any():
                factor = np.where(band[scaled] < 0, 2.0**600, 2.0**-600)
                sx, sy = dx[scaled] * factor, dy[scaled] * factor
                square[scaled] = sx * sx + sy * sy
            distance = np.sqrt(square)
            if scaled.any():
                distance[scaled] /= factor
        candidates = np.flatnonzero((s == sign) & (distance <= reach))
        left.append(len(candidates))
        right[candidates] += 1
        if nearest and len(candidates):
            # Even a row with a tie can defeat a more distant match in a column.
            group, d = band[candidates], square[candidates]
            old_group, old = best_band[candidates], best[candidates]
            same = group == old_group
            owner[candidates[same & (d == old)]] = -1
            better = candidates[(group < old_group) | (same & (d < old))]
            owner[better] = i
            best_band[better], best[better] = band[better], square[better]
            candidates = candidates[group == group.min()]
            d = square[candidates]
            candidates = candidates[d == d.min()]
        if len(candidates) == 1:
            j = int(candidates[0])
            choices.append(dict(i=i, j=j, dx=float(dx[j]), dy=float(dy[j])))
    if nearest:
        links = [e for e in choices if owner[e["j"]] == e["i"]]
    else:
        links = [e for e in choices if right[e["j"]] == 1]
    return dict(links=links, before=left, after=right.tolist())


def _bessel(z):
    """J₀ and J₂, by their series, and by Hankel's from where that loses digits: good to about 1e-11."""
    z = np.asarray(z, dtype=float)
    near, out = z < 14, []
    for n in (0, 2):
        small = np.where(near, z, 0.0)
        term = np.full(z.shape, 1.0) if n == 0 else small * small / 8
        total = term.copy()
        for j in range(1, 48):
            term = term * -(small * small) / (4 * j * (j + n))
            total += term
        large = np.where(near, 14.0, z)
        p, q, term = np.ones(z.shape), np.zeros(z.shape), np.ones(z.shape)
        for j in range(1, 26):
            term = term * (4 * n * n - (2 * j - 1) ** 2) / (8 * j * large)
            part = q if j % 2 else p
            part += -term if (j // 2) % 2 else term
        at = large - n * math.pi / 2 - math.pi / 4
        out.append(np.where(near, total, np.sqrt(2 / (math.pi * large)) * (p * np.cos(at) - q * np.sin(at))))
    return out


class Gas:
    """`density` is the usual one, n₀, and the push of the atoms on each other is g|ψ|²."""

    def __init__(self, grid, g=1.0, density=1.0, m=1.0, hbar=1.0):
        if not isinstance(grid, Grid2D):
            raise ValueError("fluid needs a Grid2D")
        positive(g=g, density=density, m=m, hbar=hbar)
        for n in grid.shape:
            if n < 4 or n & (n - 1):
                raise ValueError(f"fluid needs a power of two from 4 along each axis, got {n}")
        self.grid, self.g, self.density, self.m, self.hbar = grid, float(g), float(density), float(m), float(hbar)
        self.mu = self.g * self.density
        self.healing = self.hbar / math.sqrt(self.m * self.mu)
        self.speed = math.sqrt(self.mu / self.m)
        ks = [2 * math.pi * np.fft.fftfreq(a.n, a.dx) for a in (grid.gx, grid.gy)]
        self._k = np.meshgrid(*ks, indexing="ij")
        # The one wave that is its own opposite has no slope.
        self._slope = np.meshgrid(*(np.where(np.arange(a.n) == a.n // 2, 0.0, k) for a, k in zip((grid.gx, grid.gy), ks)), indexing="ij")
        self._k2 = self._k[0] ** 2 + self._k[1] ** 2
        # In a step the shortest wave turns by its kinetic energy, and by up to 2·arctan(mu·dt/ħ) more by the push. Half a turn in all is too much.
        turn = self.hbar * float(self._k2.max()) / (2 * self.m)
        self.longest_step = bisect(lambda dt: turn * dt + 2 * math.atan(self.mu * dt / self.hbar) - math.pi, 0.0, math.pi / turn)

    def frequency(self, k):
        """Of sound with the wavenumber k, after Bogoliubov."""
        free = (self.hbar * np.asarray(k, dtype=float)) ** 2 / (2 * self.m)
        w = np.sqrt(free * (free + 2 * self.mu)) / self.hbar
        return float(w) if w.ndim == 0 else w

    def bogoliubov(self, k):
        """The amplitudes (u, −v) of a mode and the static structure factor at zero temperature."""
        k = np.asarray(k, dtype=float)
        if not np.all((k > 0) & np.isfinite(k)):
            raise ValueError(f"bogoliubov needs wavenumbers above 0, got {k}")
        x = k * (self.healing / 2)
        y = np.hypot(1, x)
        structure = x / y
        scale = 2 * np.sqrt(structure)
        # 1 − S = 1 / (y²(1 + S)), even for short waves where S rounds to 1.
        u, v = (1 + structure) / scale, 1 / scale / (1 + structure) / y / y
        out = {"u": u, "v": v, "structure": structure}
        return {name: float(value) for name, value in out.items()} if k.ndim == 0 else out

    def fastest_fading(self, k, time):
        """The rate beyond which a loop that looks every `time`, and holds its answer, feeds this wave: none from a quarter of a turn on."""
        positive(time=time)
        w = np.asarray(self.frequency(k))
        turn = w * time
        out = np.full(w.shape, 1 / float(time))
        np.divide(np.cos(turn) * w * w * time, 4 * np.sin(turn / 2) ** 2, out=out, where=(turn > 0) & (turn < math.pi / 2))
        out = np.where(turn < math.pi / 2, out, 0.0)
        return float(out) if out.ndim == 0 else out

    def _wave(self, psi):
        return self.grid._check(np.asarray(psi, dtype=complex))

    def _real(self, f):
        return self.grid._check(np.asarray(f, dtype=float))

    def _slopes(self, f):
        f = np.fft.fft2(f)
        return [np.fft.ifft2(1j * k * f) for k in self._slope]

    def energy(self, psi, V=None):
        psi = self._wave(psi)
        n = np.abs(psi) ** 2
        moving = self.hbar**2 / (2 * self.m) * float(np.sum(self._k2 * np.abs(np.fft.fft2(psi)) ** 2)) / psi.size
        rest = self.g / 2 * (n - self.density) ** 2
        return (moving + float(np.sum(rest if V is None else rest + self._real(V) * n))) * self.grid.dA

    def motion(self, psi):
        """Total mass and momentum, centre-of-mass velocity and kinetic energies, with no vector potential."""
        weights = np.abs(np.fft.fft2(self._wave(psi))) ** 2
        per = self.grid.dA / weights.size
        total = float(np.sum(weights))
        mass = self.m * per * total
        if not math.isfinite(mass) or mass <= 0:
            raise ValueError("motion needs a finite positive total mass")
        x, y = (float(np.sum(s * weights)) for s in self._slope)
        px, py = self.hbar * per * x, self.hbar * per * y
        vx, vy = px / mass, py / mass
        bulk = (px * vx + py * vy) / 2
        # Centre before squaring to keep small ripples on a fast flow. A Nyquist wave has energy but no signed momentum.
        spread = sum((s - a / total) ** 2 + (k - s) ** 2 for k, s, a in zip(self._k, self._slope, (x, y)))
        internal = self.hbar**2 / (2 * self.m) * per * float(np.sum(weights * spread))
        return {"mass": mass, "px": px, "py": py, "vx": vx, "vy": vy, "kinetic": bulk + internal, "bulk": bulk, "internal": internal}

    def _parts(self, psi, inside):
        """√n·v and ∇√n, each along x and y, and the squeezing."""
        psi = self._wave(psi)
        size = np.abs(psi)
        slopes = [np.divide(np.conj(psi) * s, size, out=np.zeros_like(psi), where=size > 0) for s in self._slopes(psi)]
        return [s.imag for s in slopes], [s.real for s in slopes], (size**2 - self.density) * (1 if inside is None else self._real(inside))

    def spectra(self, psi, inside=None):
        flow, press, dense = self._parts(psi, inside)
        flow, press, dense, grid = [np.fft.fft2(f) for f in flow], [np.fft.fft2(f) for f in press], np.fft.fft2(dense), self.grid
        along = np.abs(self._k[0] * flow[0] + self._k[1] * flow[1]) ** 2 / np.where(self._k2 > 0, self._k2, 1)
        whole = np.abs(flow[0]) ** 2 + np.abs(flow[1]) ** 2
        dk = max(grid.gx.dk, grid.gy.dk)
        rings = math.floor(min(grid.nx * grid.gx.dk, grid.ny * grid.gy.dk) / (2 * dk) + 1e-9)
        ring = np.floor(np.sqrt(self._k2) / dk + 0.5).astype(int).ravel()
        kin = self.hbar**2 / (2 * self.m)
        out = {"k": dk * np.arange(rings + 1)}
        for name, weight, part in (("vortical", kin, whole - along), ("sound", kin, along), ("pressure", kin, np.abs(press[0]) ** 2 + np.abs(press[1]) ** 2),
                                   ("squeezed", self.g / 2, np.abs(dense) ** 2)):
            out[name] = np.bincount(ring, part.ravel(), rings + 1)[:rings + 1] * weight * grid.dA / (grid.nx * grid.ny) / dk
        return out

    def spectra_at(self, psi, k, inside=None):
        k = np.atleast_1d(np.asarray(k, dtype=float))
        if not np.all(k > 0) or not np.all(np.isfinite(k)):
            raise ValueError(f"spectra_at needs wavenumbers above 0, got {k}")
        grid = self.grid
        nx, ny = grid.shape
        flow, press, dense = self._parts(psi, inside)
        # On twice as many points each way no field meets its own images.
        (ux, uy), (px, py), dense = ([np.fft.fft2(f, (2 * nx, 2 * ny)) for f in part] for part in (flow, press, [dense]))
        twice = np.where(np.arange(nx) > 0, 2, 1)[:, None] * np.where(np.arange(ny) > 0, 2, 1) / 2

        def pairs(waves, way=1):
            """What these fields add up to with themselves, over all pairs of points i and j steps apart, forwards and backwards."""
            f = np.fft.ifft2(waves).real
            return twice * (f[:nx, :ny] + way * f[-np.arange(nx), :ny])

        x, y = np.meshgrid(np.arange(nx) * grid.dx, np.arange(ny) * grid.dy, indexing="ij")
        r2 = x * x + y * y
        r2[0, 0] = 1
        # The integral over the directions of k, done by hand: J₀ and J₂ of the distance (Bradley, Kumar, Pal and Yu, PRA 106, 043322).
        whole = pairs(np.abs(ux) ** 2 + np.abs(uy) ** 2)
        turned = ((x * x - y * y) * pairs(np.abs(ux) ** 2 - np.abs(uy) ** 2) + 2 * x * y * pairs(2 * (np.conj(ux) * uy).real, -1)) / r2
        steep, squeezed = pairs(np.abs(px) ** 2 + np.abs(py) ** 2), pairs(np.abs(dense[0]) ** 2)
        r = np.hypot(x, y)
        sums = np.empty((4, len(k)))
        for at, one in enumerate(k):
            j0, j2 = _bessel(one * r)
            sums[:, at] = np.sum(j0 * whole), np.sum(j2 * turned), np.sum(j0 * steep), np.sum(j0 * squeezed)
        kin, push = (weight * k * grid.dA**2 / (2 * math.pi) for weight in (self.hbar**2 / (2 * self.m), self.g / 2))
        return {"k": k, "vortical": kin * (sums[0] + sums[1]) / 2, "sound": kin * (sums[0] - sums[1]) / 2, "pressure": kin * sums[2], "squeezed": push * sums[3]}

    def vortices(self, psi, inside=None):
        psi, grid = self._wave(psi), self.grid
        phase = np.angle(psi)

        def corners(f):  # of each square of four points, once around it, with the grid closed on itself
            east = np.roll(f, -1, 0)
            return f, east, np.roll(east, -1, 1), np.roll(f, -1, 1)

        around = corners(phase)
        turns = sum(np.where(d > math.pi, d - 2 * math.pi, np.where(d < -math.pi, d + 2 * math.pi, d)) for d in (around[(i + 1) % 4] - around[i] for i in range(4)))
        found = np.abs(turns) > 1
        if inside is not None:
            for f in corners(self._real(inside)):
                found &= f > 0
        a, b, c, d = corners(psi)
        out = []
        for i, j in np.argwhere(found):
            # Where the plane through the four corners is zero.
            here = [v[i, j] for v in (a, b, c, d)]
            level, east, north = sum(here) / 4, (here[1] + here[2] - here[0] - here[3]) / 2, (here[2] + here[3] - here[0] - here[1]) / 2
            det = east.real * north.imag - north.real * east.imag
            at = (0.0, 0.0)
            if det != 0:
                at = ((north.real * level.imag - level.real * north.imag) / det, (level.real * east.imag - east.real * level.imag) / det)
            u, v = (min(max(w, -0.5), 0.5) + 0.5 for w in at)
            out.append({"x": float(grid.x[i] + u * grid.dx), "y": float(grid.y[j] + v * grid.dy), "sign": 1 if turns[i, j] > 0 else -1})
        return out

    def flux(self, psi, scales, V=None, loop=None):
        psi, grid = self._wave(psi), self.grid
        scales = np.atleast_1d(np.asarray(scales, dtype=float))
        if not np.all(scales > 0):
            raise ValueError(f"scales must be positive wavenumbers, got {scales}")
        n, slopes = np.abs(psi) ** 2, self._slopes(psi)
        waves = np.fft.fft2(n)
        flow = [self.hbar * np.fft.fft2((np.conj(psi) * s).imag) for s in slopes]  # of momentum
        kin = self.hbar**2 / self.m

        def stress(a, b):
            """What of the component a of momentum is carried along b, less the part along the diagonal that the push adds."""
            return kin * (np.fft.fft2((np.conj(slopes[a]) * slopes[b]).real) + self._k[a] * self._k[b] * waves / 4)

        push = self.g / 2 * np.fft.fft2(n * n)
        T = [[stress(0, 0) + push, stress(0, 1)], [None, stress(1, 1) + push]]

        def force(U):
            return None if U is None else [np.fft.fft2(-n * s.real) for s in self._slopes(self._real(U))]

        beams, steer = force(V), force(loop)
        out = {name: np.zeros(len(scales)) for name in ("held", "up", "pressure", "beams", "loop")}
        for at, K in enumerate(scales):
            blur = np.exp(-self._k2 / (2 * K * K))

            def soft(f):
                return np.fft.ifft2(f * blur).real

            mass = self.m * np.maximum(soft(waves), _THIN * self.density)
            v = [soft(f) / mass for f in flow]
            (xx, xy), (yx, yy) = ([s.real for s in self._slopes(c)] for c in v)  # how component one changes along two
            Rxx, Rxy, Ryy = (soft(T[a][b]) - mass * v[a] * v[b] for a, b in ((0, 0), (0, 1), (1, 1)))
            lean = (Rxx - Ryy) / 2
            out["held"][at] = np.sum(mass * (v[0] ** 2 + v[1] ** 2)) / 2
            out["up"][at] = np.sum(lean * (xx - yy) + Rxy * (xy + yx))
            out["pressure"][at] = np.sum((Rxx + Ryy) / 2 * (xx + yy))
            for name, F in (("beams", beams), ("loop", steer)):
                if F is not None:
                    out[name][at] = np.sum(v[0] * soft(F[0]) + v[1] * soft(F[1]))
        return {name: f * grid.dA for name, f in out.items()}

    def loop(self, rate, time, most=math.inf, delay=0):
        return Loop(self, rate, time, most, delay)

    def imprint(self, psi, vortices, side):
        psi, grid = np.array(self._wave(psi)), self.grid
        positive(side=side)
        cx, cy = _middle(grid)
        x, y = (np.clip(v - c, -side / 2, side / 2) for v, c in ((grid.x, cx), (grid.y, cy)))
        soft = _CORE * self.healing**2
        for vortex in vortices:
            X, Y, sign = vortex["x"] - cx, vortex["y"] - cy, vortex["sign"]
            if sign not in (1, -1):
                raise ValueError(f"the sign of a vortex is 1 or -1, got {sign!r}")
            if not (abs(X) < side / 2 and abs(Y) < side / 2):
                raise ValueError(f"a vortex must be inside the box, got {vortex}")
            # The flow between four walls is that of the vortex and its mirror images, and of theirs: a lattice twice as wide as the box.
            for u, v, way in ((X, Y, sign), (-side - X, Y, -sign), (X, -side - Y, -sign), (-side - X, -side - Y, sign)):
                f = _theta(x - u, y - v, 2 * side)
                r = np.abs(f)
                f = np.divide(f, r, out=np.zeros_like(f), where=r > 0)
                psi *= f if way > 0 else np.conj(f)
            r2 = np.add.outer((x - X) ** 2, (y - Y) ** 2)
            psi *= np.sqrt(r2 / (r2 + soft))
        return psi

    def settle(self, psi, V, time):
        psi, V = np.array(self._wave(psi)), self._real(V)
        positive(time=time)
        steps = max(math.floor(time * self.mu / (0.2 * self.hbar) + 0.5), 1)
        step = time / steps / self.hbar
        fade = np.exp(-step * self.hbar**2 * self._k2 / (2 * self.m))
        for _ in range(steps):
            for last in (False, True):
                psi *= np.exp(-step / 2 * (V + self.g * np.abs(psi) ** 2 - self.mu))
                if not last:
                    psi = np.fft.ifft2(np.fft.fft2(psi) * fade)
        return psi


def _theta(x, y, wide):
    """θ₁(π(x + iy)/wide) for a square lattice, but for a constant factor: zero at every place of the lattice, once around in phase."""
    out = 0
    for j in range(8):
        a = (2 * j + 1) * math.pi / wide
        size = (-1) ** j * math.exp(-math.pi * j * (j + 1))
        out = out + size * (np.multiply.outer(np.sin(a * x), np.cosh(a * y)) + 1j * np.multiply.outer(np.cos(a * x), np.sinh(a * y)))
    return out


class Loop:
    """Its potential has, for each wave, 2mΓ(k)/(n₀k²) times how fast that wave of the density changes. No Γ is more than half the fastest fading."""

    def __init__(self, gas, rate, time, most=math.inf, delay=0):
        positive(time=time, most=most)
        count_of(0, delay=delay)
        k = np.sqrt(gas._k2)
        rates = np.array([0.0] + [rate(float(v)) if callable(rate) else rate for v in k.ravel()[1:]], dtype=float).reshape(k.shape)
        if not np.all(np.isfinite(rates)):
            raise ValueError("rate must be finite for every k above 0")
        most_rate = gas.fastest_fading(k, time) / 2
        rates = np.clip(rates, -most_rate, most_rate)
        self.time, self.most, self.delay = float(time), float(most), int(delay)
        self._gain = 2 * gas.m * rates / (gas.density * np.where(k > 0, k, 1) ** 2)
        self._gas, self._last, self._waiting = gas, None, deque()

    def look(self, density):
        """The potential to go on with, after this look at the density."""
        now = np.array(self._gas._real(density))
        last, self._last = self._last, now
        push = np.zeros(now.shape)
        if last is not None:
            push = np.fft.ifft2(np.fft.fft2((now - last) / self.time) * self._gain).real.clip(-self.most, self.most)
        self._waiting.append(push)
        return self._waiting.popleft() if len(self._waiting) > self.delay else np.zeros(now.shape)


gas = Gas
