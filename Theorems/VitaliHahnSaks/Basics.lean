import Mathlib
import Theorems.VitaliHahnSaks.Equiv

/-! # Vitali–Hahn–Saks: basic facts on complex measures (Euler) -/

open MeasureTheory Filter Topology
open scoped ENNReal

universe u

namespace TuriMath.VitaliHahnSaks

variable {S : Type u} [MeasurableSpace S]

/-- If `‖ν F‖ ≤ K` for every measurable `F`, then every finite disjoint measurable family has
`∑ ‖ν (A i)‖ ≤ 4 K`. (Split into real/imaginary parts and positive/negative indices.) -/
lemma sum_norm_le_four (ν : ComplexMeasure S) (K : ℝ) (h : ∀ F, MeasurableSet F → ‖ν F‖ ≤ K)
    (k : ℕ) (A : Fin k → Set S) (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) : ∑ i, ‖ν (A i)‖ ≤ 4 * K := by
  sorry

/-- Uniform bound on `‖ν F‖` bounds the variation. -/
lemma variation_le_of_norm_le (ν : ComplexMeasure S) (K : ℝ)
    (h : ∀ F, MeasurableSet F → ‖ν F‖ ≤ K) : ν.variation Set.univ ≤ ENNReal.ofReal (4 * K) :=
  var_le_of_bound ν (4 * K) (fun k A hA hd => sum_norm_le_four ν K h k A hA hd)

/-- The variation of a complex measure is a finite measure (uses Mathlib's
`VectorMeasure.norm_apply_le_bound`). -/
lemma variation_univ_lt_top (ν : ComplexMeasure S) : ν.variation Set.univ < ⊤ := by
  sorry

instance (ν : ComplexMeasure S) : IsFiniteMeasure ν.variation :=
  ⟨variation_univ_lt_top ν⟩

/-- ε–δ absolute continuity: if `|ν| ≪ m` then small `m`-measure forces small `‖ν B‖`. -/
lemma eps_delta (ν : ComplexMeasure S) (m : Measure S) (h : ν.variation ≪ m)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : Set S, MeasurableSet B → m B < ENNReal.ofReal δ → ‖ν B‖ < ε := by
  sorry

/-- A finite measure dominating all the variations `|l n|`. -/
lemma exists_dominating (l : ℕ → ComplexMeasure S) :
    ∃ m : Measure S, IsFiniteMeasure m ∧ ∀ n, (l n).variation ≪ m := by
  sorry

end TuriMath.VitaliHahnSaks
