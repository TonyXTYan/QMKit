//! Bosons that hop between a few sites and repel each other there (spec/api.md, `hubbard`).

use std::collections::HashMap;

use crate::lindblad::{series, REACH};
use crate::matrix::state;
use crate::solve2d::tridiagonal_eigen;
use crate::{count_of, invalid, positive, Result, C64};

/// The most states a system may have.
pub const MOST: usize = 10_000;
/// The most sites it may have.
pub const LONGEST: usize = 200;
const ZERO: C64 = C64::new(0.0, 0.0);

/// What a hop makes: the state it leads to, the one it comes from, and by how much.
type Hop = (usize, usize, f64);

#[derive(Debug, Clone)]
pub struct Chain {
    pub atoms: i64,
    pub sites: usize,
    pub j: f64,
    pub hbar: f64,
    /// How many atoms are on each site, for each state: those with the most on the first site first.
    pub states: Vec<Vec<i64>>,
    place: HashMap<Vec<i64>, usize>,
    levels: Vec<f64>,
    hops: Vec<Hop>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Ground {
    pub energy: f64,
    pub psi: Vec<f64>,
}

fn occupations(atoms: i64, sites: usize) -> Vec<Vec<i64>> {
    if sites == 1 {
        return vec![vec![atoms]];
    }
    (0..=atoms)
        .rev()
        .flat_map(|n| {
            occupations(atoms - n, sites - 1)
                .into_iter()
                .map(move |rest| [vec![n], rest].concat())
        })
        .collect()
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

fn spread(v: &[f64]) -> (f64, f64) {
    v.iter()
        .fold((f64::INFINITY, f64::NEG_INFINITY), |(lo, hi), &x| {
            (lo.min(x), hi.max(x))
        })
}

impl Chain {
    pub fn new(atoms: i64, sites: i64, j: f64, u: f64, ring: bool, hbar: f64) -> Result<Self> {
        count_of("atoms", atoms, 1, i64::MAX)?;
        count_of("sites", sites, 1, i64::MAX)?;
        positive(&[("hbar", hbar)])?;
        if !(j.is_finite() && j >= 0.0 && u.is_finite()) {
            return invalid("J and U must be finite, and J not negative");
        }
        if sites as u64 > LONGEST as u64 {
            return invalid(format!("at most {LONGEST} sites, got {sites}"));
        }
        let mut count = 1.0;
        for k in 1..sites {
            count *= (atoms as f64 + k as f64) / k as f64;
            if count > MOST as f64 + 0.5 {
                return invalid(format!("more than {MOST} states"));
            }
        }
        let sites = sites as usize;
        let states = occupations(atoms, sites);
        let place = states.iter().cloned().zip(0..).collect();
        let levels = states
            .iter()
            .map(|n| u / 2.0 * n.iter().map(|v| (v * (v - 1)) as f64).sum::<f64>())
            .collect();
        let mut it = Chain {
            atoms,
            sites,
            j,
            hbar,
            states,
            place,
            levels,
            hops: Vec::new(),
        };
        let mut bonds: Vec<_> = (1..sites).map(|b| (b - 1, b)).collect();
        if ring && sites > 2 {
            bonds.push((sites - 1, 0));
        }
        it.hops = bonds
            .iter()
            .flat_map(|&(a, b)| [it.hop(a, b), it.hop(b, a)].concat())
            .map(|(to, from, by)| (to, from, j * by))
            .collect();
        Ok(it)
    }

    /// a_i†a_j for two different sites.
    fn hop(&self, i: usize, j: usize) -> Vec<Hop> {
        self.states
            .iter()
            .enumerate()
            .filter(|(_, n)| n[j] > 0)
            .map(|(from, n)| {
                let mut after = n.clone();
                after[j] -= 1;
                after[i] += 1;
                (self.place[&after], from, ((n[j] * after[i]) as f64).sqrt())
            })
            .collect()
    }

    /// Lanczos, from the even sum of all states: with J > 0 the ground state is positive everywhere, so that sum has something of it.
    pub fn ground(&self) -> Ground {
        let size = self.states.len();
        let mut basis = vec![vec![1.0 / (size as f64).sqrt(); size]];
        let (mut along, mut beside) = (Vec::new(), Vec::new());
        let (lo, hi) = spread(&self.levels);
        let reach = lo.abs().max(hi.abs()) + 4.0 * self.j * self.atoms as f64;
        loop {
            let last = &basis[basis.len() - 1];
            let mut w: Vec<f64> = last.iter().zip(&self.levels).map(|(x, e)| e * x).collect();
            for &(to, from, by) in &self.hops {
                w[to] -= by * last[from];
            }
            along.push(dot(&w, last));
            for _ in 0..2 {
                for v in &basis {
                    let s = dot(v, &w);
                    w.iter_mut().zip(v).for_each(|(w, v)| *w -= s * v);
                }
            }
            let rest = dot(&w, &w).sqrt();
            let n = basis.len();
            let mut one = vec![0.0; n * n];
            one.iter_mut().step_by(n + 1).for_each(|x| *x = 1.0);
            let mut e = beside.clone();
            e.push(0.0);
            let (values, vectors) = tridiagonal_eigen(along.clone(), e, one);
            let mix = &vectors[0];
            if rest * mix[n - 1].abs() <= 1e-15 * reach || n == size {
                let mut psi = vec![0.0; size];
                for (v, m) in basis.iter().zip(mix) {
                    psi.iter_mut().zip(v).for_each(|(p, x)| *p += m * x);
                }
                let by = dot(&psi, &psi).sqrt() * psi.iter().sum::<f64>().signum();
                return Ground {
                    energy: values[0],
                    psi: psi.iter().map(|x| x / by).collect(),
                };
            }
            basis.push(w.iter().map(|x| x / rest).collect());
            beside.push(rest);
        }
    }

    fn check(&self, psi: &[C64]) -> Result<()> {
        state(psi, "psi", Some(self.states.len()))
    }

    /// The state at each of the times, which need no order.
    pub fn evolve(&self, psi: &[C64], times: &[f64]) -> Result<Vec<Vec<C64>>> {
        self.check(psi)?;
        if !times.iter().all(|t| t.is_finite()) {
            return invalid("t must be finite");
        }
        let (lo, hi) = spread(&self.levels);
        let middle = (lo + hi) / 2.0;
        let levels: Vec<f64> = self.levels.iter().map(|e| e - middle).collect();
        let mut sums: Vec<f64> = levels.iter().map(|e| e.abs()).collect();
        self.hops.iter().for_each(|&(to, _, by)| sums[to] += by);
        let rate = spread(&sums).1 / self.hbar;
        let act = |v: &[C64]| -> Vec<C64> {
            let mut out: Vec<C64> = v.iter().zip(&levels).map(|(z, e)| z * e).collect();
            for &(to, from, by) in &self.hops {
                out[to] -= by * v[from];
            }
            out.iter()
                .map(|z| C64::new(z.im, -z.re) / self.hbar)
                .collect()
        };
        let mut order: Vec<usize> = (0..times.len()).collect();
        order.sort_by(|&a, &b| times[a].total_cmp(&times[b]));
        let mut out = vec![Vec::new(); times.len()];
        let (mut now, mut at) = (0.0, psi.to_vec());
        for i in order {
            let span = times[i] - now;
            let parts = (rate * span.abs() / REACH).ceil() as usize;
            for _ in 0..parts {
                at = series(act, &at, span / parts as f64).1;
            }
            now = times[i];
            let turn = C64::from_polar(1.0, -middle * now / self.hbar);
            out[i] = at.iter().map(|z| z * turn).collect();
        }
        Ok(out)
    }

    fn weights(&self, psi: &[C64]) -> Result<Vec<f64>> {
        self.check(psi)?;
        let all: f64 = psi.iter().map(|z| z.norm_sqr()).sum();
        Ok(psi.iter().map(|z| z.norm_sqr() / all).collect())
    }

    /// The mean number of atoms on each site.
    pub fn numbers(&self, psi: &[C64]) -> Result<Vec<f64>> {
        let w = self.weights(psi)?;
        Ok((0..self.sites)
            .map(|k| {
                self.states
                    .iter()
                    .zip(&w)
                    .map(|(n, w)| n[k] as f64 * w)
                    .sum()
            })
            .collect())
    }

    pub fn variance(&self, psi: &[C64]) -> Result<Vec<f64>> {
        let (w, mean) = (self.weights(psi)?, self.numbers(psi)?);
        let off = |n: &Vec<i64>, k: usize| (n[k] as f64 - mean[k]).powi(2);
        Ok((0..self.sites)
            .map(|k| self.states.iter().zip(&w).map(|(n, w)| off(n, k) * w).sum())
            .collect())
    }

    /// `⟨a_i†a_j⟩`, row by row.
    pub fn coherence(&self, psi: &[C64]) -> Result<Vec<C64>> {
        let sites = self.sites;
        let all: f64 = psi.iter().map(|z| z.norm_sqr()).sum();
        let mut out = vec![ZERO; sites * sites];
        for (i, n) in self.numbers(psi)?.into_iter().enumerate() {
            out[i * (sites + 1)] = C64::new(n, 0.0);
            for j in 0..i {
                let sum: C64 = self
                    .hop(i, j)
                    .iter()
                    .map(|&(to, from, by)| psi[to].conj() * by * psi[from])
                    .sum();
                out[i * sites + j] = sum / all;
                out[j * sites + i] = sum.conj() / all;
            }
        }
        Ok(out)
    }

    /// The atoms with a phase of k from one site to the next, at each k.
    pub fn momentum(&self, psi: &[C64], k: &[f64]) -> Result<Vec<f64>> {
        let (c, sites) = (self.coherence(psi)?, self.sites);
        let at = |k: &f64| {
            let turn =
                |q: usize| C64::from_polar(1.0, k * ((q / sites) as f64 - (q % sites) as f64));
            c.iter()
                .enumerate()
                .map(|(q, z)| (z * turn(q)).re)
                .sum::<f64>()
                / sites as f64
        };
        Ok(k.iter().map(at).collect())
    }
}

/// The largest zJ/U at which a lattice is a Mott insulator with `filling` atoms on each site, in mean field, at each μ/U.
pub fn lobe(mu: &[f64], filling: i64) -> Result<Vec<f64>> {
    count_of("filling", filling, 1, i64::MAX)?;
    let n = filling as f64;
    Ok(mu
        .iter()
        .map(|&m| {
            if (n - 1.0..=n).contains(&m) {
                (n - m) * (m - n + 1.0) / (1.0 + m)
            } else {
                0.0
            }
        })
        .collect())
}
