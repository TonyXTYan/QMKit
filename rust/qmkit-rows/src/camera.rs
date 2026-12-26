//! The sum behind the camera's picture in the lab of photon pairs, as `expose` in demos/parts/spdc-camera.js has it: the same steps in the
//! same order. The two differ only where their e^x, sin and ln round the last digit another way.

use core::f64::consts::PI;

const REACH: f64 = 40.0;
const FINE: f64 = 0.02;
/// Numbers for an edge between two colours.
const EACH: usize = 17;

/// How much light comes through at each mismatch, and tables of the areas under it.
struct Matching<'a> {
    once: &'a [f64],
    twice: &'a [f64],
    gauss: bool,
    all: f64,
    tail: f64,
    end: f64,
}

fn look(table: &[f64], v: f64) -> f64 {
    let at = v / FINE;
    let i = (at as usize).min(table.len() - 2);
    table[i] + (at - i as f64) * (table[i + 1] - table[i])
}

impl<'a> Matching<'a> {
    fn new(once: &'a [f64], twice: &'a [f64], gauss: bool) -> Self {
        let (all, tail) = if gauss {
            ((3.0 * PI).sqrt() / 2.0, 0.0)
        } else {
            (PI / 2.0, 0.5)
        };
        let end = twice[(REACH / FINE) as usize];
        Self {
            once,
            twice,
            gauss,
            all,
            tail,
            end,
        }
    }
    fn under(&self, u: f64) -> f64 {
        let w = u.abs();
        if w < REACH {
            look(self.twice, w)
        } else {
            self.end + self.all * (w - REACH) - self.tail * (w / REACH).ln()
        }
    }
    fn area(&self, x: f64, blur: f64) -> f64 {
        if blur > 0.02 {
            return (self.under(x + blur) - self.under(x - blur)) / (2.0 * blur);
        }
        let v = x.abs();
        let y = if v >= REACH {
            self.all - self.tail / v
        } else {
            look(self.once, v)
        };
        if x < 0.0 {
            -y
        } else {
            y
        }
    }
    fn square(&self, x: f64) -> f64 {
        let v = if self.gauss {
            (-x * x / 6.0).exp()
        } else if x.abs() < 1e-4 {
            1.0 - x * x / 6.0
        } else {
            x.sin() / x
        };
        v * v
    }
    fn mean(&self, a: f64, b: f64) -> f64 {
        if (b - a).abs() < 0.05 {
            self.square((a + b) / 2.0)
        } else {
            (self.area(b, 0.0) - self.area(a, 0.0)) / (b - a)
        }
    }
}

/// Adds to each place of a row how much kz falls short there of its value straight ahead: `fallBy` in js/crystals.js.
fn fall(wave: &[f64], x: &[f64], y: f64, out: &mut [f64]) {
    let [kind, a, b, c, d, e, f, g] = *wave else {
        return;
    };
    let y2 = y * y;
    if kind == 0.0 {
        for (o, &x) in out.iter_mut().zip(x) {
            let t = a * x * x + b * y2;
            *o += (t / (d + (d * d - t).sqrt()) + c * x) * e;
        }
    } else {
        let p = b * y2;
        for (o, &x) in out.iter_mut().zip(x) {
            let q = c * x * x;
            let more = 2.0 * a * (p - q) - (p + q) * (p + q);
            let root = (a * a - more).max(0.0).sqrt();
            let w = f * more / (a.abs() + root) + d * y2 + e * x * x;
            *o += w / (g + (g * g - w).sqrt());
        }
    }
}

/// What there is to work out, as spdc-camera.js says.
pub struct Job<'a> {
    pub waves: &'a [f64],
    pub cells: &'a [f64],
    pub edges: usize,
    pub kinds: usize,
    pub once: &'a [f64],
    pub twice: &'a [f64],
    pub n: usize,
    pub rows: usize,
    pub reach: f64,
    pub half: f64,
    pub gauss: bool,
}

/// `work` has room for `2 edges n + 3 n` numbers, and `out` for four for each kind and point.
pub fn all(job: &Job, work: &mut [f64], out: &mut [f64]) {
    let &Job { edges, n, rows, .. } = job;
    let it = Matching::new(job.once, job.twice, job.gauss);
    let at = |i: usize| ((2.0 * (i as f64 + 0.5)) / n as f64 - 1.0) * job.reach;
    let (lags, rest) = work.split_at_mut(2 * edges * n);
    let (mut now, mut above) = lags.split_at_mut(edges * n);
    let (xs, rest) = rest.split_at_mut(n);
    let last = &mut rest[..n];
    for (a, x) in xs.iter_mut().enumerate() {
        *x = at(a);
    }
    out.fill(0.0);
    for kind in 0..job.kinds {
        let waves = &job.waves[kind * edges * EACH..];
        for b in 0..rows {
            let y = at(b);
            let from = 4 * n * (kind * rows + b);
            let row = &mut out[from..from + 4 * n];
            for e in 0..edges {
                let wave = &waves[EACH * e..EACH * (e + 1)];
                let (done, rest) = now.split_at_mut(e * n);
                let lag = &mut rest[..n];
                lag.fill(0.0);
                fall(&wave[1..9], xs, y, lag);
                fall(&wave[9..17], xs, y, lag);
                for v in lag.iter_mut() {
                    *v = (wave[0] + *v) * job.half;
                }
                let up = &above[e * n..(e + 1) * n];
                let cell = &job.cells[4 * e..4 * e + 4];
                let size = cell[0];
                for a in 0..n {
                    let here = lag[a];
                    let side = if a > 0 {
                        (here - lag[a - 1]).abs()
                    } else {
                        0.0
                    };
                    let over_it = if b > 0 { (here - up[a]).abs() } else { 0.0 };
                    let near = 0.5 * (side + over_it);
                    let next = it.area(here, near);
                    if size >= 0.0 {
                        let before = done[(e - 1) * n + a];
                        let over = here - before;
                        let middle = (before + here) / 2.0;
                        let v = size
                            * if over.abs() > 0.05 {
                                ((next - last[a]) / over).max(0.0)
                            } else {
                                it.mean(middle - near, middle + near)
                            };
                        let to = &mut row[4 * a..4 * a + 4];
                        to[0] += v;
                        for i in 1..4 {
                            to[i] += v * cell[i];
                        }
                    }
                    last[a] = next;
                }
            }
            core::mem::swap(&mut now, &mut above);
        }
    }
}
