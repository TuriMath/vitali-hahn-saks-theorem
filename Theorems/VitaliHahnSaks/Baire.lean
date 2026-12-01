import Mathlib
import Theorems.VitaliHahnSaks.Basics

/-! # Vitali–Hahn–Saks: the Baire category step (Euler) -/

open MeasureTheory Filter Topology
open scoped ENNReal

universe u

namespace TuriMath.VitaliHahnSaks

variable {S : Type u} [MeasurableSpace S]

/-- **Uniform absolute continuity** (the Baire-category core): a setwise convergent sequence of
complex measures, each `≪ m` for a finite `m`, is uniformly absolutely continuous w.r.t. `m`.
Proof: the indicators of measurable sets form a closed (hence complete) subset of `L¹(m)`;
`F_k = {A | ∀ n p ≥ k, ‖λ_n A - λ_p A‖ ≤ ε}` are closed and cover it; Baire gives a ball in some
`F_k`; every `B` with `m B` small is a difference of two sets in that ball. -/
lemma uac (l : ℕ → ComplexMeasure S)
    (hconv : ∀ B : Set S, MeasurableSet B → ∃ c : ℂ, Tendsto (fun n => l n B) atTop (𝓝 c))
    (m : Measure S) [IsFiniteMeasure m] (hac : ∀ n, (l n).variation ≪ m)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : Set S, MeasurableSet B → m B < ENNReal.ofReal δ →
      ∀ n, ‖l n B‖ < ε := by
  sorry

end TuriMath.VitaliHahnSaks
