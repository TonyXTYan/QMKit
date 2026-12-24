//! Runner of tools/bench.py for `qmkit-core`, with nothing between it and the machine:  qmkit-cross-bench cases.txt repeats warmups min_ms
use std::collections::HashMap;
use std::f64::consts::PI;
use std::hint::black_box;
use std::time::Instant;

use qmkit_core::bragg::{Pulse, Shape, Tone};
use qmkit_core::evolve1d::SplitStep as Split1;
use qmkit_core::evolve2d::SplitStep as Split2;
use qmkit_core::fluid::{self, Gas, Vortex};
use qmkit_core::scatter::Piecewise;
use qmkit_core::{solve1d, solve2d, Grid, Grid2D, C64};

struct Plan {
    repeats: usize,
    warmups: usize,
    min_ms: f64,
}

impl Plan {
    /// Times `run`, and gives the end of its row: how many calls went into a sample, the samples and what `check` says of the answer.
    fn measure<T>(&self, run: impl Fn() -> T, check: impl Fn(&T) -> Vec<(&'static str, f64)>) -> String {
        let batch = |calls: usize| {
            let start = Instant::now();
            for _ in 0..calls {
                black_box(run());
            }
            start.elapsed().as_secs_f64() * 1e3 / calls as f64
        };
        batch(1);
        let mut calls = 1;
        for _ in 0..=self.warmups {
            calls = ((self.min_ms / batch(calls).max(1e-6)).ceil() as usize).max(1); // each a better guess of how many last min_ms
        }
        let samples: Vec<String> = (0..self.repeats).map(|_| number(batch(calls))).collect();
        let said: Vec<String> = check(&run()).iter().map(|(name, v)| format!("\"{name}\": {}", number(*v))).collect();
        format!("\"calls\": {calls}, \"samples_ms\": [{}], \"check\": {{{}}}", samples.join(", "), said.join(", "))
    }
}

fn number(x: f64) -> String {
    assert!(x.is_finite(), "not a number: {x}");
    format!("{x}")
}

fn gaussian(x: f64, t: f64, sigma: f64, x0: f64, k: f64) -> C64 {
    let z = C64::new(1.0, t / (2.0 * sigma * sigma));
    let d = x - x0 - k * t;
    (2.0 * PI * sigma * sigma).powf(-0.25) / z.sqrt() * (-d * d / (4.0 * sigma * sigma * z) + C64::new(0.0, k * (x - x0 - k * t / 2.0))).exp()
}

fn norm2(psi: &[C64]) -> f64 {
    psi.iter().map(|z| z.norm_sqr()).sum()
}

fn wave_check(exact: Vec<C64>, cell: f64) -> impl Fn(&Vec<C64>) -> Vec<(&'static str, f64)> {
    move |psi| {
        let off: f64 = psi.iter().zip(&exact).map(|(a, b)| (a - b).norm_sqr()).sum();
        vec![("l2", (off * cell).sqrt()), ("norm", norm2(psi) * cell)]
    }
}

fn level_check(energies: &[f64], continuum: &[f64]) -> Vec<(&'static str, f64)> {
    let rel = energies.iter().zip(continuum).map(|(a, b)| (a / b - 1.0).abs()).fold(0.0, f64::max);
    vec![("energy0", energies[0]), ("rel", rel)]
}

fn fluid_start(n: usize) -> (Grid2D, Gas, Vec<f64>, Vec<C64>) {
    let grid = Grid2D::periodic([n, n], [n as f64, n as f64], [0.0, 0.0]).unwrap();
    let gas = Gas::new(&grid, 1.0, 1.0, 1.0, 1.0).unwrap();
    let side = 0.89 * n as f64;
    let v = fluid::walls(&grid, side, 5.0, 1.0).unwrap();
    let flat: Vec<C64> = v.iter().map(|&v| C64::new((1.0 - v).max(0.0).sqrt(), 0.0)).collect();
    let still = gas.settle(&flat, &v, 4.0).unwrap();
    let place = |i: usize, by: f64| (((i as f64 + 0.5) * by) % 1.0 - 0.5) * 0.9 * side;
    let vortices: Vec<Vortex> =
        (0..48).map(|i| Vortex { x: place(i, 0.7548776662466927), y: place(i, 0.5698402909980532), sign: if i % 2 == 1 { 1 } else { -1 } }).collect();
    let psi = gas.settle(&gas.imprint(&still, &vortices, side).unwrap(), &v, 2.0).unwrap();
    (grid, gas, v, psi)
}

/// The row of a case, or None for one that the library does not have.
fn timed(plan: &Plan, name: &str, settings: &HashMap<&str, &str>) -> Option<String> {
    let real = |key: &str| -> f64 { settings[key].parse().unwrap_or_else(|_| panic!("{name}: {key} is not a number")) };
    let whole = |key: &str| real(key) as usize;
    Some(match name {
        "free1d" => {
            let (n, dt, steps) = (whole("n"), real("dt"), whole("steps"));
            let grid = Grid::periodic(n, 32.0, 0.0).unwrap();
            let at = |t: f64| -> Vec<C64> { grid.x.iter().map(|&x| gaussian(x, t, 0.6, -4.0, 5.0)).collect() };
            let (v, psi0) = (vec![0.0; n], at(0.0));
            plan.measure(|| Split1::new(&grid, &v, dt, 1.0, 1.0, None, 0.0).unwrap().step(&psi0, steps).unwrap(), wave_check(at(dt * steps as f64), grid.dx))
        }
        "harmonic1d" => {
            let (n, dt, steps) = (whole("n"), real("dt"), whole("steps"));
            let grid = Grid::periodic(n, 20.0, 0.0).unwrap();
            let v: Vec<f64> = grid.x.iter().map(|&x| x * x / 2.0).collect();
            let psi0: Vec<C64> = grid.x.iter().map(|&x| C64::new(PI.powf(-0.25) * (-x * x / 2.0).exp(), 0.0)).collect();
            let turn = C64::new(0.0, -0.5 * dt * steps as f64).exp();
            let exact = psi0.iter().map(|z| z * turn).collect();
            plan.measure(|| Split1::new(&grid, &v, dt, 1.0, 1.0, None, 0.0).unwrap().step(&psi0, steps).unwrap(), wave_check(exact, grid.dx))
        }
        "free2d" => {
            let (n, dt, steps) = (whole("n"), real("dt"), whole("steps"));
            let grid = Grid2D::periodic([n, n], [24.0, 24.0], [0.0, 0.0]).unwrap();
            let at = |t: f64| -> Vec<C64> {
                let y: Vec<C64> = grid.gy.x.iter().map(|&y| gaussian(y, t, 0.8, 1.0, -1.0)).collect();
                grid.gx.x.iter().flat_map(|&x| y.iter().map(move |b| gaussian(x, t, 0.7, -3.0, 2.0) * b).collect::<Vec<_>>()).collect()
            };
            let (v, psi0) = (vec![0.0; n * n], at(0.0));
            plan.measure(|| Split2::new(&grid, &v, dt, 1.0, 1.0, None, None).unwrap().step(&psi0, steps, None).unwrap(), wave_check(at(dt * steps as f64), grid.da()))
        }
        "eigen1d" => {
            let (n, count) = (whole("n"), whole("count"));
            let (grid, v) = (Grid::dirichlet(n, 0.0, 1.0).unwrap(), vec![0.0; n]);
            let continuum: Vec<f64> = (1..=count).map(|j| (PI * j as f64).powi(2) / 2.0).collect();
            plan.measure(|| solve1d::eigen(&v, &grid, 1.0, 1.0, count).unwrap(), |out| level_check(&out.energies, &continuum))
        }
        "eigen2d" => {
            let (n, count) = (whole("n"), whole("count"));
            let (grid, v) = (Grid2D::periodic([n, n], [3.0, 2.0], [0.0, 0.0]).unwrap(), vec![0.0; n * n]);
            let level = |j: usize, wide: f64| (PI * j as f64 / wide).powi(2) / 2.0;
            let mut continuum: Vec<f64> = (1..n).flat_map(|i| (1..n).map(move |j| level(i, 3.0) + level(j, 2.0))).collect();
            continuum.sort_by(f64::total_cmp);
            plan.measure(|| solve2d::eigen(&v, &grid, None, 1.0, 1.0, count).unwrap(), |out| level_check(&out.energies, &continuum))
        }
        "barrier" => {
            let width = real("width");
            let each: Vec<f64> = (0..whole("energies")).map(|i| [0.2, 0.8, 1.0, 1.0 + 1e-10, 1.2, 4.0][i % 6]).collect();
            let right = |e: f64| {
                if e == 1.0 {
                    return 1.0 / (1.0 + width * width / 2.0);
                }
                let w = (2.0 * (e - 1.0).abs()).sqrt() * width;
                1.0 / (1.0 + if e < 1.0 { w.sinh() } else { w.sin() }.powi(2) / (4.0 * e * (e - 1.0).abs()))
            };
            plan.measure(
                || {
                    let thing = Piecewise::new(vec![0.0, width], vec![0.0, 1.0, 0.0], 1.0, 1.0).unwrap();
                    each.iter().map(|&e| thing.solve(e).unwrap()).collect::<Vec<_>>()
                },
                |out| {
                    let off = out.iter().zip(&each).map(|(s, &e)| (s.T - right(e)).abs()).fold(0.0, f64::max);
                    let flux = out.iter().map(|s| (s.T + s.R - 1.0).abs()).fold(0.0, f64::max);
                    vec![("T", out[out.len() - 1].T), ("max_abs", off), ("flux", flux)]
                },
            )
        }
        "bragg" => {
            let (order, rabi, width, offset, step) = (real("order") as i64, real("rabi"), real("width"), real("offset"), real("step"));
            plan.measure(
                || Pulse::new(order, rabi, width, Shape::Square, step, 3.0, vec![Tone::WHOLE]).unwrap().amplitudes(offset, width / 2.0).unwrap(),
                |(orders, psi)| vec![("transfer", psi[orders.iter().position(|&m| m == order).unwrap()].norm_sqr())],
            )
        }
        "fluid" | "spectra" => {
            let (dt, steps) = (real("dt"), whole("steps"));
            let (grid, gas, v, psi) = fluid_start(whole("n"));
            let run = || Split2::new(&grid, &v, dt, 1.0, 1.0, None, None).unwrap().with_push(1.0).unwrap().step(&psi, steps, None).unwrap();
            if name == "fluid" {
                plan.measure(run, |out| vec![("energy", gas.energy(out, Some(&v)).unwrap()), ("norm", norm2(out) * grid.da())])
            } else {
                let later = run();
                plan.measure(
                    || gas.spectra(&later, None).unwrap(),
                    |out| vec![("sound", out.sound.iter().sum()), ("vortical", out.vortical.iter().sum()), ("rings", out.k.len() as f64)],
                )
            }
        }
        _ => return None,
    })
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let [_, path, repeats, warmups, min_ms] = &args[..] else { panic!("cases.txt repeats warmups min_ms") };
    let plan = Plan { repeats: repeats.parse().unwrap(), warmups: warmups.parse().unwrap(), min_ms: min_ms.parse().unwrap() };
    let mut rows = Vec::new();
    for (number, line) in std::fs::read_to_string(path).unwrap().lines().enumerate() {
        let mut words = line.split_whitespace();
        let Some(name) = words.next() else { continue };
        if let Some(row) = timed(&plan, name, &words.filter_map(|w| w.split_once('=')).collect()) {
            rows.push(format!("{{\"line\": {number}, {row}}}"));
        }
    }
    println!("{{\"runtime\": \"native\", \"rows\": [{}]}}", rows.join(", "));
}
