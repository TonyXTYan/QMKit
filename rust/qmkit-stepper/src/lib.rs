//! A 2D split-step that stays in WebAssembly between calls.
//!
//! `qmkit-wasm` sends the grid, the potential and the wave with every call and plans the transforms again, which keeps it free of
//! handles but costs a demo, with its two steps to a picture, more than the steps themselves. This module does it the other way, to
//! show what that is worth: an instance holds one stepper and its wave. `demos/gpu/backends.js` drives it and nothing else uses it.
//!
//! `input(len)` makes room for V, then the mask, A_x and A_y if there are any, and gives the address. `open(...)` builds the
//! stepper from that: 0 if all is well, 1 if not. The potential is V + g|ψ|². `potential()` takes another V from the same room, and
//! ψ stays. `wave()` is the address of ψ, `size` pairs of doubles, to write a new one into.
//! `run(steps)` goes on from it, and `picture()` writes ψ down as pairs of floats, which is what a page draws from, and gives the
//! address. `absorbed()` is what the mask has taken so far.

use std::cell::RefCell;

use qmkit_core::evolve2d::SplitStep;
use qmkit_core::{Grid2D, Result, C64};

struct Held {
    stepper: SplitStep,
    psi: Vec<C64>,
    room: Vec<C64>,
    /// Empty without a mask.
    absorbed: Vec<f64>,
    picture: Vec<f32>,
}

thread_local! {
    static IN: RefCell<Vec<f64>> = const { RefCell::new(Vec::new()) };
    static HELD: RefCell<Option<Held>> = const { RefCell::new(None) };
}

fn held<T>(none: T, f: impl FnOnce(&mut Held) -> T) -> T {
    HELD.with(|h| h.borrow_mut().as_mut().map_or(none, f))
}

#[no_mangle]
pub extern "C" fn input(len: usize) -> *mut f64 {
    IN.with(|b| {
        let mut b = b.borrow_mut();
        b.clear();
        b.resize(len, 0.0);
        b.as_mut_ptr()
    })
}

fn build(
    fields: &[f64],
    n: [usize; 2],
    length: [f64; 2],
    [dt, m, hbar, g]: [f64; 4],
    [masked, magnetic]: [bool; 2],
) -> Result<Held> {
    // The stepper takes no notice of where the grid's middle is.
    let grid = Grid2D::periodic(n, length, [0.0, 0.0])?;
    let size = grid.size();
    let part = |k: usize| fields.get(k * size..(k + 1) * size).unwrap_or(&[]);
    let first = 1 + usize::from(masked);
    let stepper = SplitStep::new(
        &grid,
        part(0),
        dt,
        m,
        hbar,
        masked.then(|| part(1)),
        magnetic.then(|| [part(first), part(first + 1)]),
    )?
    .with_push(g)?;
    Ok(Held {
        stepper,
        psi: vec![C64::new(0.0, 0.0); size],
        room: vec![C64::new(0.0, 0.0); size],
        absorbed: vec![0.0; if masked { size } else { 0 }],
        picture: vec![0.0; 2 * size],
    })
}

#[allow(clippy::too_many_arguments)]
#[no_mangle]
pub extern "C" fn open(
    nx: usize,
    ny: usize,
    length_x: f64,
    length_y: f64,
    dt: f64,
    m: f64,
    hbar: f64,
    g: f64,
    masked: u32,
    magnetic: u32,
) -> u32 {
    let fields = IN.with(|b| std::mem::take(&mut *b.borrow_mut()));
    let made = build(
        &fields,
        [nx, ny],
        [length_x, length_y],
        [dt, m, hbar, g],
        [masked != 0, magnetic != 0],
    )
    .ok();
    let status = u32::from(made.is_none());
    HELD.with(|h| *h.borrow_mut() = made);
    status
}

#[no_mangle]
pub extern "C" fn potential() -> u32 {
    let v = IN.with(|b| std::mem::take(&mut *b.borrow_mut()));
    held(1, |h| u32::from(h.stepper.set_potential(&v).is_err()))
}

#[no_mangle]
pub extern "C" fn wave() -> *mut C64 {
    held(std::ptr::null_mut(), |h| h.psi.as_mut_ptr())
}

#[no_mangle]
pub extern "C" fn absorbed() -> *mut f64 {
    held(std::ptr::null_mut(), |h| h.absorbed.as_mut_ptr())
}

#[no_mangle]
pub extern "C" fn run(steps: usize) -> u32 {
    held(1, |h| {
        let taken = (!h.absorbed.is_empty()).then_some(h.absorbed.as_mut_slice());
        u32::from(
            h.stepper
                .advance(&mut h.psi, &mut h.room, steps, taken)
                .is_err(),
        )
    })
}

#[no_mangle]
pub extern "C" fn picture() -> *const f32 {
    held(std::ptr::null(), |h| {
        for (out, p) in h.picture.chunks_exact_mut(2).zip(&h.psi) {
            out[0] = p.re as f32;
            out[1] = p.im as f32;
        }
        h.picture.as_ptr()
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn it_goes_on_from_where_it_was() {
        let n = [16, 32];
        let size = n[0] * n[1];
        let noise = |k: usize| ((k * 7919 + 13) % 101) as f64 / 101.0;
        let (v, a): (Vec<f64>, Vec<f64>) = (0..size).map(|q| (noise(q), noise(q + size))).unzip();
        let mask: Vec<f64> = (0..size).map(|q| 1.0 - 0.01 * noise(3 * q)).collect();
        let psi: Vec<C64> = (0..size)
            .map(|q| C64::new(noise(5 * q), noise(q + 9)))
            .collect();
        let grid = Grid2D::periodic(n, [8.0, 9.0], [0.0, 0.0]).unwrap();
        let field = v.clone();
        let one = |v: &[f64]| {
            SplitStep::new(&grid, v, 0.01, 1.3, 0.8, Some(&mask), Some([&a, &field]))
                .and_then(|s| s.with_push(0.6))
                .unwrap()
        };
        let mut taken = vec![0.0; size];
        let other: Vec<f64> = v.iter().map(|v| 1.0 - v).collect();
        let want = one(&v).step(&psi, 5, Some(&mut taken)).unwrap();
        let want = one(&other).step(&want, 2, Some(&mut taken)).unwrap();

        let fields = [&v[..], &mask, &a, &v].concat();
        let mut h = build(&fields, n, [8.0, 9.0], [0.01, 1.3, 0.8, 0.6], [true, true]).unwrap();
        h.psi.copy_from_slice(&psi);
        for (steps, v) in [(2, None), (3, None), (2, Some(&other))] {
            if let Some(v) = v {
                h.stepper.set_potential(v).unwrap();
            }
            h.stepper
                .advance(&mut h.psi, &mut h.room, steps, Some(&mut h.absorbed))
                .unwrap();
        }
        assert!(h.psi.iter().zip(&want).all(|(p, q)| (p - q).norm() < 1e-13));
        assert!(h
            .absorbed
            .iter()
            .zip(&taken)
            .all(|(p, q)| (p - q).abs() < 1e-15));
        // Too few numbers, or a grid it cannot transform.
        assert!(build(
            &fields[..size],
            n,
            [8.0, 9.0],
            [0.01, 1.0, 1.0, 0.0],
            [true, false]
        )
        .is_err());
        assert!(build(
            &fields,
            [15, 32],
            [8.0, 9.0],
            [0.01, 1.0, 1.0, 0.0],
            [false, false]
        )
        .is_err());
    }
}
