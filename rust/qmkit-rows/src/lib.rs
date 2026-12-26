//! The passes that js/fluid.js spends its time in: the transforms of a square of numbers, the turn of every wave by its kinetic energy,
//! the kick by the potential and the push of the atoms, and products of fields with tables.
//!
//! They work in place on the page's own arrays, which it lays out in this module's memory, real and imaginary parts apart as js/fluid.js has
//! them. Nothing is planned, copied or allocated here, so the memory never grows and the page's views of it stay good. Each does the same
//! operations in the same order as its twin in js/fluid.js and so gives the same numbers to the last bit. With SIMD they go two at a time: rows are
//! combined with rows, number by number, which the compiler turns into that by itself.
//!
//! `field` has the sums of another lab, the quantum field.

mod camera;
mod field;

use core::slice::{from_raw_parts, from_raw_parts_mut};

/// Four rows at a time, each as long as the shortest given.
struct Four<'a>([&'a mut [f64]; 4]);

/// The rows that start at `from`, `from + by` and so on, `wide` numbers of each.
fn four(a: &mut [f64], from: usize, by: usize, wide: usize) -> Four<'_> {
    let (a0, rest) = a[from..].split_at_mut(by);
    let (a1, rest) = rest.split_at_mut(by);
    let (a2, a3) = rest.split_at_mut(by);
    Four([
        &mut a0[..wide],
        &mut a1[..wide],
        &mut a2[..wide],
        &mut a3[..wide],
    ])
}

/// The three turns of a butterfly: e^{-iθ}, e^{-2iθ} and e^{-3iθ}, or their opposites.
type Turns = [[f64; 2]; 3];

fn there(Four(re): Four, Four(im): Four, [[w1r, w1i], [w2r, w2i], [w3r, w3i]]: Turns) {
    let ([r0, r1, r2, r3], [i0, i1, i2, i3]) = (re, im);
    let n = r0.len();
    let (r1, r2, r3) = (&mut r1[..n], &mut r2[..n], &mut r3[..n]);
    let (i0, i1, i2, i3) = (&mut i0[..n], &mut i1[..n], &mut i2[..n], &mut i3[..n]);
    for q in 0..n {
        let (s0r, s0i, d0r, d0i) = (r0[q] + r2[q], i0[q] + i2[q], r0[q] - r2[q], i0[q] - i2[q]);
        let (s1r, s1i, d1r, d1i) = (r1[q] + r3[q], i1[q] + i3[q], r1[q] - r3[q], i1[q] - i3[q]);
        r0[q] = s0r + s1r;
        i0[q] = s0i + s1i;
        let (r, i) = (s0r - s1r, s0i - s1i);
        r1[q] = r * w2r - i * w2i;
        i1[q] = r * w2i + i * w2r;
        let (r, i) = (d0r + d1i, d0i - d1r);
        r2[q] = r * w1r - i * w1i;
        i2[q] = r * w1i + i * w1r;
        let (r, i) = (d0r - d1i, d0i + d1r);
        r3[q] = r * w3r - i * w3i;
        i3[q] = r * w3i + i * w3r;
    }
}

fn back(Four(re): Four, Four(im): Four, [[w1r, w1i], [w2r, w2i], [w3r, w3i]]: Turns) {
    let ([r0, r1, r2, r3], [i0, i1, i2, i3]) = (re, im);
    let n = r0.len();
    let (r1, r2, r3) = (&mut r1[..n], &mut r2[..n], &mut r3[..n]);
    let (i0, i1, i2, i3) = (&mut i0[..n], &mut i1[..n], &mut i2[..n], &mut i3[..n]);
    for q in 0..n {
        let (c1r, c1i) = (r1[q] * w2r - i1[q] * w2i, r1[q] * w2i + i1[q] * w2r);
        let (c2r, c2i) = (r2[q] * w1r - i2[q] * w1i, r2[q] * w1i + i2[q] * w1r);
        let (c3r, c3i) = (r3[q] * w3r - i3[q] * w3i, r3[q] * w3i + i3[q] * w3r);
        let (s0r, s0i, s1r, s1i) = (r0[q] + c1r, i0[q] + c1i, r0[q] - c1r, i0[q] - c1i);
        let (d0r, d0i, d1r, d1i) = (c2r + c3r, c2i + c3i, c2r - c3r, c2i - c3i);
        r0[q] = s0r + d0r;
        i0[q] = s0i + d0i;
        r1[q] = s1r - d1i;
        i1[q] = s1i + d1r;
        r2[q] = s0r - d0r;
        i2[q] = s0i - d0i;
        r3[q] = s1r + d1i;
        i3[q] = s1i - d1r;
    }
}

fn pairs(re: &mut [f64], im: &mut [f64], n: usize, wide: usize) {
    for a in [re, im] {
        for two in a.chunks_exact_mut(2 * n) {
            let (p, q) = two.split_at_mut(n);
            for (p, q) in p[..wide].iter_mut().zip(&mut q[..wide]) {
                (*p, *q) = (*p + *q, *p - *q);
            }
        }
    }
}

/// cos and −sin of 2πk/n for all k below n.
struct Table<'a> {
    cos: &'a [f64],
    sin: &'a [f64],
}

impl Table<'_> {
    fn turns(&self, at: usize, way: f64) -> Turns {
        [1, 2, 3].map(|m| [self.cos[m * at], way * self.sin[m * at]])
    }
}

/// Along the first axis of n rows, for the first `wide` numbers of each: forward by decimation in frequency.
fn forward_rows(re: &mut [f64], im: &mut [f64], n: usize, table: &Table, wide: usize) {
    let mut len = n;
    while len >= 4 {
        let quarter = len / 4;
        for block in (0..n).step_by(len) {
            for k in 0..quarter {
                let (at, by) = ((block + k) * n, quarter * n);
                there(
                    four(re, at, by, wide),
                    four(im, at, by, wide),
                    table.turns(k * (n / len), 1.0),
                );
            }
        }
        len /= 4;
    }
    if len == 2 {
        pairs(re, im, n, wide);
    }
}

/// Back by decimation in time, times n.
fn inverse_rows(re: &mut [f64], im: &mut [f64], n: usize, table: &Table, wide: usize) {
    let odd = n.trailing_zeros() % 2 == 1;
    if odd {
        pairs(re, im, n, wide);
    }
    let mut len = if odd { 8 } else { 4 };
    while len <= n {
        let quarter = len / 4;
        for block in (0..n).step_by(len) {
            for k in 0..quarter {
                let (at, by) = ((block + k) * n, quarter * n);
                back(
                    four(re, at, by, wide),
                    four(im, at, by, wide),
                    table.turns(k * (n / len), -1.0),
                );
            }
        }
        len *= 4;
    }
}

/// In place, in blocks that stay in the cache.
fn transpose(a: &mut [f64], n: usize) {
    const B: usize = 16;
    for i0 in (0..n).step_by(B) {
        for j0 in (i0..n).step_by(B) {
            for i in i0..(i0 + B).min(n) {
                for j in (if i0 == j0 { i + 1 } else { j0 })..(j0 + B).min(n) {
                    a.swap(i * n + j, j * n + i);
                }
            }
        }
    }
}

/// e^{iu}, good to 1e-11 below 0.3, and from there by halves and doubling. Only sums and products, so that it is the same everywhere.
fn turn_by(u: f64) -> [f64; 2] {
    let (mut v, mut twice) = (u, 0);
    while v.abs() >= 0.3 && twice < 60 {
        v /= 2.0;
        twice += 1;
    }
    let w = v * v;
    let mut c = 1.0 - w * (0.5 - w * (1.0 / 24.0 - w * (1.0 / 720.0 - w / 40320.0)));
    let mut s = v * (1.0 - w * (1.0 / 6.0 - w * (1.0 / 120.0 - w * (1.0 / 5040.0 - w / 362880.0))));
    for _ in 0..twice {
        (c, s) = (1.0 - 2.0 * s * s, 2.0 * s * c);
    }
    [c, s]
}

fn kick_all(re: &mut [f64], im: &mut [f64], v: &[f64], by: f64, rub: f64) {
    const B: usize = 64;
    let mut u = [0.0; B];
    for ((re, im), v) in re.chunks_mut(B).zip(im.chunks_mut(B)).zip(v.chunks(B)) {
        let n = re.len();
        let (im, v, u) = (&mut im[..n], &v[..n], &mut u[..n]);
        let mut wild = false;
        for q in 0..n {
            u[q] = by * (v[q] + re[q] * re[q] + im[q] * im[q] - 1.0);
        }
        for u in u.iter() {
            wild |= !(*u < 0.3 && *u > -0.3);
        }
        if wild || rub != 0.0 {
            for q in 0..n {
                let [mut c, mut s] = turn_by(u[q]);
                if rub != 0.0 {
                    let f = (rub * u[q]).exp();
                    c *= f;
                    s *= f;
                }
                (re[q], im[q]) = (re[q] * c - im[q] * s, re[q] * s + im[q] * c);
            }
            continue;
        }
        for q in 0..n {
            let (v, w) = (u[q], u[q] * u[q]);
            let c = 1.0 - w * (0.5 - w * (1.0 / 24.0 - w * (1.0 / 720.0 - w / 40320.0)));
            let s =
                v * (1.0 - w * (1.0 / 6.0 - w * (1.0 / 120.0 - w * (1.0 / 5040.0 - w / 362880.0))));
            (re[q], im[q]) = (re[q] * c - im[q] * s, re[q] * s + im[q] * c);
        }
    }
}

/// Views of what the page has laid out.
///
/// # Safety
/// `at` must be the address of `len` numbers in the page's part of the memory, and no two views that are written to may overlap.
unsafe fn read<'a>(at: *const f64, len: usize) -> &'a [f64] {
    from_raw_parts(at, len)
}
/// # Safety
/// As for `read`.
unsafe fn write<'a>(at: *mut f64, len: usize) -> &'a mut [f64] {
    from_raw_parts_mut(at, len)
}

/// Where the page may lay out its arrays: everything from here to the end of the memory is its own.
#[no_mangle]
pub extern "C" fn free() -> usize {
    #[cfg(target_arch = "wasm32")]
    {
        core::arch::wasm32::memory_size(0) * 65536
    }
    #[cfg(not(target_arch = "wasm32"))]
    0
}

/// Waves, in place, second axis first and both in bit-reversed order. Only the first `wide` numbers of each row are not zero.
///
/// # Safety
/// `re` and `im` are n·n numbers each, apart from each other, `cos` and `sin` n each: see `read`.
#[no_mangle]
pub unsafe extern "C" fn forward(
    re: *mut f64,
    im: *mut f64,
    n: usize,
    cos: *const f64,
    sin: *const f64,
    wide: usize,
) {
    let (re, im) = (write(re, n * n), write(im, n * n));
    let table = Table {
        cos: read(cos, n),
        sin: read(sin, n),
    };
    forward_rows(re, im, n, &table, wide);
    transpose(re, n);
    transpose(im, n);
    forward_rows(re, im, n, &table, n);
}

/// Back again, times n·n, for the first `wide` numbers of each row.
///
/// # Safety
/// As for `forward`.
#[no_mangle]
pub unsafe extern "C" fn inverse(
    re: *mut f64,
    im: *mut f64,
    n: usize,
    cos: *const f64,
    sin: *const f64,
    wide: usize,
) {
    let (re, im) = (write(re, n * n), write(im, n * n));
    let table = Table {
        cos: read(cos, n),
        sin: read(sin, n),
    };
    inverse_rows(re, im, n, &table, n);
    transpose(re, n);
    transpose(im, n);
    inverse_rows(re, im, n, &table, wide);
}

/// Each number times c + is.
///
/// # Safety
/// All four are `size` numbers: see `read`.
#[no_mangle]
pub unsafe extern "C" fn turn(
    re: *mut f64,
    im: *mut f64,
    c: *const f64,
    s: *const f64,
    size: usize,
) {
    let (re, im) = (write(re, size), write(im, size));
    let (c, s) = (read(c, size), read(s, size));
    for q in 0..size {
        (re[q], im[q]) = (re[q] * c[q] - im[q] * s[q], re[q] * s[q] + im[q] * c[q]);
    }
}

/// Each number times e^{iu} with u = by·(V + |ψ|² − 1), and times e^{rub·u}.
///
/// # Safety
/// All three are `size` numbers: see `read`.
#[no_mangle]
pub unsafe extern "C" fn kick(
    re: *mut f64,
    im: *mut f64,
    v: *const f64,
    size: usize,
    by: f64,
    rub: f64,
) {
    kick_all(write(re, size), write(im, size), read(v, size), by, rub);
}

/// The camera's picture in the lab of photon pairs: see camera.rs.
///
/// # Safety
/// `waves` are 17·kinds·edges numbers, `cells` 4·edges, `once` and `twice` `table` each, `work` (2·edges + 3)·n and `out` 4·kinds·rows·n: see `read`.
#[allow(clippy::too_many_arguments)]
#[no_mangle]
pub unsafe extern "C" fn expose(
    waves: *const f64,
    cells: *const f64,
    edges: usize,
    kinds: usize,
    once: *const f64,
    twice: *const f64,
    table: usize,
    n: usize,
    rows: usize,
    reach: f64,
    half: f64,
    gauss: usize,
    work: *mut f64,
    out: *mut f64,
) {
    let job = camera::Job {
        waves: read(waves, 17 * kinds * edges),
        cells: read(cells, 4 * edges),
        edges,
        kinds,
        once: read(once, table),
        twice: read(twice, table),
        n,
        rows,
        reach,
        half,
        gauss: gauss != 0,
    };
    camera::all(
        &job,
        write(work, (2 * edges + 3) * n),
        write(out, 4 * kinds * rows * n),
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    fn noise(k: usize) -> f64 {
        ((k * 7919 + 13) % 101) as f64 / 101.0 - 0.5
    }

    #[test]
    fn a_wave_comes_out_where_it_belongs_and_goes_back() {
        for n in [8usize, 16, 32] {
            let (cos, sin): (Vec<f64>, Vec<f64>) = (0..n)
                .map(|k| core::f64::consts::TAU * k as f64 / n as f64)
                .map(|a| (a.cos(), -a.sin()))
                .unzip();
            let (re, im): (Vec<f64>, Vec<f64>) =
                (0..n * n).map(|q| (noise(q), noise(3 * q + 1))).unzip();
            let (mut a, mut b) = (re.clone(), im.clone());
            let (c, s) = (cos.as_ptr(), sin.as_ptr());
            unsafe { forward(a.as_mut_ptr(), b.as_mut_ptr(), n, c, s, n) };
            // The sum written out, for a few waves.
            let bits = n.trailing_zeros();
            for (kx, ky) in [(0, 0), (1, 0), (0, 3), (5, n - 2)] {
                let (mut r, mut i) = (0.0, 0.0);
                for q in 0..n * n {
                    let at = (kx * (q / n) + ky * (q % n)) % n;
                    r += re[q] * cos[at] - im[q] * sin[at];
                    i += re[q] * sin[at] + im[q] * cos[at];
                }
                let place = |k: usize| k.reverse_bits() >> (usize::BITS - bits);
                let q = place(ky) * n + place(kx);
                assert!(
                    (a[q] - r).abs() < 1e-12 && (b[q] - i).abs() < 1e-12,
                    "{n} {kx} {ky}"
                );
            }
            unsafe { inverse(a.as_mut_ptr(), b.as_mut_ptr(), n, c, s, n) };
            let size = (n * n) as f64;
            assert!(a.iter().zip(&re).all(|(p, q)| (p / size - q).abs() < 1e-14));
            assert!(b.iter().zip(&im).all(|(p, q)| (p / size - q).abs() < 1e-14));
        }
    }

    #[test]
    fn a_kick_is_a_turn() {
        for u in [0.0, 0.1, -0.29, 0.31, 1.25, -7.0, 40.0] {
            let [c, s] = turn_by(u);
            assert!(
                (c - f64::cos(u)).abs() < 1e-8 && (s - f64::sin(u)).abs() < 1e-8,
                "{u}"
            );
        }
        let size = 130;
        let (mut re, mut im): (Vec<f64>, Vec<f64>) =
            (0..size).map(|q| (noise(q), noise(q + 50))).unzip();
        let was: Vec<[f64; 2]> = re.iter().zip(&im).map(|(a, b)| [*a, *b]).collect();
        let v: Vec<f64> = (0..size)
            .map(|q| if q > 70 { 5.0 } else { noise(q) })
            .collect();
        kick_all(&mut re, &mut im, &v, -0.25, 0.01);
        for q in 0..size {
            let [a, b] = was[q];
            let u = -0.25 * (v[q] + a * a + b * b - 1.0);
            let f = f64::exp(0.01 * u);
            let want = [a * u.cos() - b * u.sin(), a * u.sin() + b * u.cos()].map(|v| v * f);
            assert!((re[q] - want[0]).abs() < 1e-9 && (im[q] - want[1]).abs() < 1e-9);
        }
    }
}
