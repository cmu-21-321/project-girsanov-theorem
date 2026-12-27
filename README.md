# Girsanov's Theorem in Lean 4

A machine-checked proof of a finite-time version of Girsanov's theorem, written in [Lean 4](https://lean-lang.org/) with [Mathlib](https://github.com/leanprover-community/mathlib4).

**[Read the report (PDF)](report/report.pdf)**

## What it says

Girsanov's theorem says that adding a drift to a Brownian motion has the same effect as changing the probability measure. In finance, this is the step behind risk-neutral pricing: change the measure, and discounted asset prices lose their drift.

We prove it for Brownian motion observed at finitely many times $0 = t_0 < t_1 < \dots < t_n$, with a fixed drift $\theta_k$ on each step. Suppose the increments $\Delta W_k \sim \mathcal{N}(0, \Delta t_k)$ are independent under $P$, and define $Q$ by

$$\frac{dQ}{dP} = \exp\Big(-\sum_k \theta_k\,\Delta W_k - \tfrac12 \sum_k \theta_k^2\,\Delta t_k\Big).$$

Then under $Q$ the shifted increments $\Delta W_k + \theta_k \Delta t_k$ are again independent, with the same laws $\mathcal{N}(0, \Delta t_k)$.

## Main theorem

From [Girsanov/FiniteTime.lean](Girsanov/FiniteTime.lean):

```lean
theorem girsanov_increments (hmeas : ∀ k, Measurable (ΔW k)) (hind : iIndepFun ΔW P)
    (hlaw : ∀ k, P.map (ΔW k) = gaussianReal 0 (g.Δt k)) (θ : Fin n → ℝ) :
    (girsanovMeasure P g θ ΔW).map (fun ω k ↦ ΔW k ω + θ k * (g.Δt k : ℝ))
      = incrementLaw g
```

It follows from `girsanov_gaussian_pi`, a general version for any finite family of independent Gaussians, including zero variances, stated using only Mathlib's own definitions.

## How the proof works

1. **Transfer:** move the density from the sample space to the law of the increments.
2. **Independence:** that law is a product of Gaussians.
3. **Split:** a product density acts on a product measure one factor at a time.
4. **Tilt:** on each factor, completing the square shows the weight shifts the mean by $-\theta_k \Delta t_k$.
5. **Shift:** adding $\theta_k \Delta t_k$ brings the mean back to zero.

## Results

The source contains no `sorry` (Lean's marker for a missing proof).

| Result | Lean name | File |
|---|---|---|
| Gaussian tilt (one step) | `gaussianReal_withDensity_tiltWeight` | [GaussianTilt](Girsanov/GaussianTilt.lean) |
| Transfer of a density to a law | `map_withDensity_comp` | [SingleTime](Girsanov/SingleTime.lean) |
| Product densities | `pi_withDensity` | [DensityTransfer](Girsanov/DensityTransfer.lean) |
| **Girsanov for the increments** | `girsanov_gaussian_pi`, `girsanov_increments` | [FiniteTime](Girsanov/FiniteTime.lean) |
| Girsanov for the walk | `girsanov_gaussian_partialSum`, `girsanov_walk` | [Walk](Girsanov/Walk.lean) |
| Girsanov at a single time | `girsanov_single_time` | [SingleTime](Girsanov/SingleTime.lean) |
| $Q$ is a probability measure | `isProbabilityMeasure_girsanovMeasure` | [SingleTime](Girsanov/SingleTime.lean) |

Shared definitions and supporting lemmas are in [Basic](Girsanov/Basic.lean).

Table 1 of the report lists the last two results as unfinished. Both are proved in this repository.

## Scope

This is not the full continuous-time theorem. The drift is a fixed number on each step, not a random process, and Brownian motion enters only through its independent Gaussian increments. The report explains why we chose this scope.

## Build it

Install Lean through [elan](https://github.com/leanprover/elan), which picks up the right version from `lean-toolchain`. Then run:

```bash
lake exe cache get   # downloads prebuilt Mathlib; compiling it takes hours
lake build           # checks every proof
```

## Team

By Hagen Qian, Preme Warasittichai and Farin Weinger, 2026.

- **Preme:** time grid, Girsanov density and measure, Gaussian tilt lemma, theorem for the walk
- **Hagen:** single-time theorem, proof that $Q$ is a probability measure, basic density lemmas
- **Farin:** product densities, main finite-time theorem

See [COLLABORATION.md](COLLABORATION.md) for full contributions and [AI_USE.md](AI_USE.md) for how we used AI assistance.
