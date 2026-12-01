import Mathlib

/-!
# Vitali–Hahn–Saks theorem — statement B (Gauss)

Source: Wikipedia, "Vitali–Hahn–Saks theorem", sections "Preliminaries" and
"Statement of the theorem" (quoted on TuriMath/vitali-hahn-saks-theorem#1).
Bullets 1 (countable additivity and boundedness) and 2 (absolute continuity) only.

This version is deliberately elementary: the limit `λ` is the plain set function
`B ↦ lim λₙ(B)` (via `limUnder`), its countable additivity is stated with `HasSum`, the
total variation bound is stated as a bound on finite sums `∑ᵢ ‖λ(Aᵢ)‖` over finite
families of pairwise disjoint measurable sets, and absolute continuity is stated as
"`m(B) = 0 → λ(B) = 0` for measurable `B`".

## Line-by-line mapping (source → Lean)

* "Let (S, 𝓑) be a measurable space" → `∀ (S : Type u) [MeasurableSpace S]`;
  `B ∈ 𝓑` ↔ `MeasurableSet B`.
* "(λₙ)ₙ≥₁ a sequence of finite complex measures" → `μs : ℕ → ComplexMeasure S`
  (countably additive, `ℂ`-valued, `0` on `∅`). Indexing from `0` instead of `1` is a
  harmless shift.
* "the pointwise limit lim λₙ(B) exists in ℂ for every B ∈ 𝓑" →
  `∀ B, MeasurableSet B → ∃ c : ℂ, Tendsto (fun n => μs n B) atTop (𝓝 c)`.
* "Define λ(B) = lim λₙ(B)" → `lim B := limUnder atTop (fun n => μs n B)` (the `let`).
* "λ is countably additive" → for every sequence `A : ℕ → Set S` of pairwise disjoint
  measurable sets, `HasSum (fun i => lim (A i)) (lim (⋃ i, A i))`.
  (`λ(∅) = 0` follows, so this is "λ is a finite complex measure".)
* "sup_n ‖λₙ‖_TV < ∞" → `∃ C : ℝ, ∀ n k (A : Fin k → Set S)`, `A` measurable and pairwise
  disjoint `→ ∑ i, ‖μs n (A i)‖ ≤ C`. Here `‖λ‖_TV = |λ|(S)` is the sup over partitions of
  `S` of `∑ ‖λ(A)‖`; this sup equals the sup of finite sums over finite disjoint measurable
  families (a countable sum is the sup of its partial sums, and adding the complement
  to a finite family only adds a nonnegative term).
* "‖λ‖_TV < ∞" → the same finite-sum bound for `lim`.
* "m a finite measure on (S, 𝓑)" → `∀ m : Measure S, IsFiniteMeasure m → …`.
* "λₙ ≪ m for all n" (|λₙ|(B) = 0 whenever m(B) = 0) →
  `∀ n B, MeasurableSet B → m B = 0 → μs n B = 0`. Equivalent: if `m B = 0` then every
  measurable subset of `B` is `m`-null, so every partition sum for `|λₙ|(B)` vanishes.
* "λ ≪ m" → `∀ B, MeasurableSet B → m B = 0 → lim B = 0` (same equivalence).
* "for every ε > 0 there is a δ > 0 so that m(B) < δ implies |λₙ(B)| < ε uniformly for all
  n" → `∀ ε > 0, ∃ δ > 0, ∀ B, MeasurableSet B → m B < ENNReal.ofReal δ → ∀ n, ‖μs n B‖ < ε`.
* The example `m = Σ |λₙ| / (2ⁿ(1 + ‖λₙ‖_TV))` is only an illustration (issue notes), so it
  is not part of the statement.
-/

open MeasureTheory Filter Topology

universe u

namespace TuriMath.VitaliHahnSaks.B

/-- Vitali–Hahn–Saks, bullets 1 and 2, elementary phrasing. -/
def Statement : Prop :=
  ∀ (S : Type u) [MeasurableSpace S] (μs : ℕ → ComplexMeasure S),
    (∀ B : Set S, MeasurableSet B → ∃ c : ℂ, Tendsto (fun n => μs n B) atTop (𝓝 c)) →
    let lim : Set S → ℂ := fun B => limUnder atTop (fun n => μs n B)
    -- Bullet 1: countable additivity
    (∀ A : ℕ → Set S, (∀ i, MeasurableSet (A i)) → Pairwise (Function.onFun Disjoint A) →
        HasSum (fun i => lim (A i)) (lim (⋃ i, A i))) ∧
    -- Bullet 1: sup_n ‖λₙ‖_TV < ∞
    (∃ C : ℝ, ∀ (n k : ℕ) (A : Fin k → Set S), (∀ i, MeasurableSet (A i)) →
        Pairwise (Function.onFun Disjoint A) → ∑ i, ‖μs n (A i)‖ ≤ C) ∧
    -- Bullet 1: ‖λ‖_TV < ∞
    (∃ C : ℝ, ∀ (k : ℕ) (A : Fin k → Set S), (∀ i, MeasurableSet (A i)) →
        Pairwise (Function.onFun Disjoint A) → ∑ i, ‖lim (A i)‖ ≤ C) ∧
    -- Bullet 2: absolute continuity
    (∀ m : Measure S, IsFiniteMeasure m →
      (∀ n B, MeasurableSet B → m B = 0 → μs n B = 0) →
        (∀ B, MeasurableSet B → m B = 0 → lim B = 0) ∧
        (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ B : Set S, MeasurableSet B →
            m B < ENNReal.ofReal δ → ∀ n, ‖μs n B‖ < ε))

/-! ## Sanity section: the hypotheses can all hold at once -/

section Sanity

/-- A concrete nonzero complex measure on `Bool`: the point mass at `true` (real part). -/
noncomputable def pt : ComplexMeasure Bool :=
  (Measure.dirac true).toSignedMeasure.toComplexMeasure 0

lemma pt_apply (B : Set Bool) : pt B = ((Measure.dirac true B).toReal : ℂ) := by
  have hB : MeasurableSet B := MeasurableSet.of_discrete
  rw [pt, SignedMeasure.toComplexMeasure_apply, Measure.toSignedMeasure_apply_measurable hB]
  apply Complex.ext <;> simp [Measure.real]

/-- Concrete case: `pt {true} = 1`. -/
example : pt {true} = 1 := by simp [pt_apply]

/-- Concrete case: `pt {false} = 0`. -/
example : pt {false} = 0 := by simp [pt_apply]

/-- The sequence `λₙ = (1 + 1/(n+1)) • pt` converges setwise: for `B = {true}`,
`λₙ(B) = 1 + 1/(n+1) → 1`. -/
example : Tendsto (fun n : ℕ => ((1 + 1 / ((n : ℂ) + 1)) • pt) {true}) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (1 : ℂ) + 1 / ((n : ℂ) + 1)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  simpa [pt_apply, smul_apply] using h

/-- The convergence hypothesis holds for `λₙ = (1 + 1/(n+1)) • pt` on every set. -/
example : ∀ B : Set Bool, MeasurableSet B →
    ∃ c : ℂ, Tendsto (fun n : ℕ => ((1 + 1 / ((n : ℂ) + 1)) • pt) B) atTop (𝓝 c) := by
  intro B _
  refine ⟨pt B, ?_⟩
  have h : Tendsto (fun n : ℕ => (1 : ℂ) + 1 / ((n : ℂ) + 1)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  simpa [smul_apply] using h.mul_const (pt B)

/-- Bullet 2's hypotheses hold together: `m = dirac true` is finite and each
`λₙ = (1 + 1/(n+1)) • pt` vanishes on `m`-null sets. -/
example : IsFiniteMeasure (Measure.dirac true : Measure Bool) ∧
    ∀ (n : ℕ) (B : Set Bool), MeasurableSet B → Measure.dirac true B = 0 →
      ((1 + 1 / ((n : ℂ) + 1)) • pt) B = 0 := by
  refine ⟨inferInstance, fun n B _ hB => ?_⟩
  simp [smul_apply, pt_apply, hB]

/-- The limit set function of a constant sequence is that measure (so `lim` is the intended
`λ`): here `lim {true} = 1` for `λₙ = pt`. -/
example : limUnder atTop (fun _ : ℕ => pt {true}) = 1 := by
  rw [tendsto_const_nhds.limUnder_eq]; simp [pt_apply]

/-- Uniform absolute continuity is not vacuous: for `pt` and `m = dirac true`,
`m {true} = 1`, so `δ = 1/2` excludes `{true}` and every admissible `B` has `pt B = 0`. -/
example : ∀ B : Set Bool, Measure.dirac true B < ENNReal.ofReal (1 / 2) → pt B = 0 := by
  intro B hB
  by_cases h : true ∈ B
  · have : Measure.dirac true B = 1 := by simp [h]
    rw [this] at hB
    norm_num [ENNReal.ofReal_lt_one] at hB
  · simp [pt_apply, h]

end Sanity

end TuriMath.VitaliHahnSaks.B
