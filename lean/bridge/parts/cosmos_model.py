"""The definitions of PlanckLine, DarkMatter and Clumping, in numbers."""
import numpy as np

PLANCK = 1.22089e19
REDUCED = PLANCK / np.sqrt(8 * np.pi)


def ball(n):
    return [1, 2][n] if n < 2 else ball(n - 2) * 2 * np.pi / n


size = lambda n, d: (REDUCED**2 / d ** (n + 2)) ** (1 / n)


def strength(n, d, e):
    """PlanckLine.strength_split, and without extra dimensions einstein_line."""
    return e**2 / (8 * np.pi * REDUCED**2) + (ball(n) / (8 * np.pi) * (e / d) ** (n + 2) if n else 0)


def own_scale(n, d):
    """The one energy between d and 2d at which it is 1."""
    a, b = d, 2 * d
    for _ in range(100):
        c = (a + b) / 2
        a, b = (c, b) if strength(n, d, c) < 1 else (a, c)
    return a


def grade(states, y):
    """DarkMatter.neutral_iff and neutral_z, as the lab words them, for a hypercharge in sixths."""
    top = (states - 1) / 2
    if abs(y / 6) > top or round(6 * top + y) % 6:
        return "no"
    return "hardly" if y else "could"


square = lambda l, m, e, a: l / a**4 + m / a**3 + e
brake = lambda l, m, e, a: (-4 * l / a**4 - 3 * m / a**3) / (2 * square(l, m, e, a))


def simpson(f, a, b, n):
    x = np.linspace(a, b, n + 1)
    return (b - a) / (3 * n) * np.sum(f(x) * np.where((np.arange(n + 1) % n) == 0, 1, np.where(np.arange(n + 1) % 2, 4, 2)))


def ripples(dark, gas, light, d0, d1, start, end, free=1 / 1090.8, n=6000):
    """Clumping.in_log for two kinds of matter, the second held until `free`: by the rule of Heun and small steps of ln a, not by the code's way."""
    empty = 1 - dark - gas - light
    u = np.log(start)
    y = np.array([d0, d1, 0.0, 0.0])

    def slope(u, y, held):
        a = np.exp(u)
        pull = 1.5 * (dark * y[0] + (0 if held else gas * y[2])) / (a**3 * square(light, dark + gas, empty, a))
        drag = 2 + brake(light, dark + gas, empty, a)
        return np.array([y[1], pull - drag * y[1], 0 if held else y[3], 0 if held else pull - drag * y[3]])

    for stop, held in ((np.log(free), True), (np.log(end), False)):
        h = (stop - u) / n
        for _ in range(n):
            k = slope(u, y, held)
            y, u = y + h / 2 * (k + slope(u + h, y + h * k, held)), u + h
    return y


def sound(k, gas, light, hub, free=1 / 1090.8):
    """Clumping.swing with sound_speed, and the closed form of how far sound gets, for gas alone. What is left of the wave comes from the fits of Eisenstein and Hu."""
    load = 31.5e3 * gas * hub**2 * (2.7255 / 2.7) ** -4
    reach = lambda a: 2 / np.sqrt(3 * load * gas) * np.log(np.sqrt(1 + load * a) + np.sqrt(load * (a + light / gas))) * 2997.92458 / hub
    way = reach(free) - reach(0)
    speed = 1 / np.sqrt(3 * (1 + load * free))
    return -np.tan(k * way) * k * speed * 2997.92458 / hub / (free * np.sqrt(square(light, gas, 1 - gas - light, free)))
