"""The definitions of Pool, PoolOdds and PoolWaves, written out as they stand in Lean. See `../model.py`."""
import numpy as np


# --- Pool.lean


def meets(x, y, vx, vy, r):
    """None is the module's Infinity."""
    b, c = x * vx + y * vy, x * x + y * y - r * r
    d = b * b - (vx * vx + vy * vy) * c
    return None if b >= 0 else 0. if c <= 0 else None if d < 0 else c / (-b + np.sqrt(d))


def knock(a, b):
    """The velocities after a hit; `a` and `b` are x, y, vx, vy."""
    to = b[:2] - a[:2]
    d = np.sqrt(to @ to)
    w = (a[2:] - b[2:]) @ to / d
    return np.concatenate([a[2:] - w * to / d, b[2:] + w * to / d])


def fly(t): return np.array([[1, 0, t, 0], [0, 1, 0, t], [0, 0, 1, 0], [0, 0, 0, 1.]])


def spreads(t, c): return fly(t) @ c @ fly(t).T                                    # spreads_eq


def turn(e, f): return np.array([[e, -f, 0, 0], [f, e, 0, 0], [0, 0, e, -f], [0, 0, f, e]])


def wave(a, b, hb, e, f): return turn(e, f) @ np.diag([a**2, b**2, (hb / (2 * a))**2, (hb / (2 * b))**2]) @ turn(e, f).T      # wave_eq


def image(n): return np.diag([-1. if i % 2 == n else 1. for i in range(4)])


def cushion(n, c): return image(n) @ c @ image(n).T                                # cushion_eq


def roots(c):
    """Row by row, as the structure `Roots` says."""
    T = np.zeros_like(c)
    for i in range(len(c)):
        for j in range(i):
            T[i, j] = (c[i, j] - T[i, :j] @ T[j, :j]) / T[j, j] if T[j, j] > 1e-9 else 0
        T[i, i] = np.sqrt(max(c[i, i] - T[i, :i] @ T[i, :i], 0))
    return T


# --- PoolOdds.lean


def draw(u, v): return np.sqrt(-2 * np.log(1 - u)) * np.array([np.cos(2 * np.pi * v), np.sin(2 * np.pi * v)])      # Normal.draw


def lot(L, w, u): return u - w if w <= u else u - w + L


def keptAll(least, u, ws):
    out = []
    for w in ws:
        out.append(least if u < w else 0.)
        u = lot(least, w, u)
    return out


def room(ws, goal):
    """`room_right`: the first k at which the loop stops, and the weight that is handed out."""
    w = sorted(ws, reverse=True)
    k = next(k for k in range(goal) if k == goal - 1 or w[k] * (goal - k) < sum(w[k:]))
    return k, sum(w[k:]) / (goal - k)


places = np.array([[1., 0, 0, 0], [0, 1, 0, 0]])


def seen(c, H, V): return H @ c @ H.T + V * np.eye(len(H))


def gain(c, H, V): return c @ H.T @ np.linalg.inv(seen(c, H, V))


def told(c, H, V): return c - gain(c, H, V) @ H @ c


def like(e, S): return np.exp(-e @ np.linalg.inv(S) @ e / 2) / np.sqrt(np.linalg.det(S))      # the last term of read_square, without the 2 pi


def drop(ws, least=1e-6):
    """`drop_small`: which branches stay after a reading, and with what weights."""
    stay = ws > least
    return stay, ws[stay] / ws[stay].sum()


def on_table(q, half=(16.8, 7.8)):
    """Not in Lean: the lab puts a middle that a reading takes beyond a cushion back on it."""
    return np.concatenate([np.clip(q[:2], -np.array(half), half), q[2:]])


# --- PoolWaves.lean


def kick(hb, V): return hb * hb / (4 * V)


def noise(D, rate, dt): return D * D / (8 * rate * dt)                             # read_rate
