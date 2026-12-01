import Mathlib
import Theorems.VitaliHahnSaks.Baire

/-! # Vitali–Hahn–Saks: uniform boundedness (Euler) -/

open MeasureTheory Filter Topology
open scoped ENNReal

universe u

namespace TuriMath.VitaliHahnSaks

variable {S : Type u} [MeasurableSpace S]

/-- Uniform bound `‖λ_n F‖ ≤ K` for all `n` and measurable `F`, given convergence and a finite
dominating measure.  Proof: by `uac` small sets (m < δ) are bounded by 1; split `S` into finitely
many pieces, each of `m`-measure `< δ` or `δ`-indivisible (every measurable subset or its
complement in the piece has `m < δ`); on an indivisible piece `E`, a subset `F` has either
`m F < δ` or `m (E \ F) < δ`, so `‖λ_n F‖ ≤ sup_n ‖λ_n E‖ + 1`, finite since `(λ_n E)` converges. -/
lemma exists_uniform_bound (l : ℕ → ComplexMeasure S)
    (hconv : ∀ B : Set S, MeasurableSet B → ∃ c : ℂ, Tendsto (fun n => l n B) atTop (𝓝 c))
    (m : Measure S) [IsFiniteMeasure m] (hac : ∀ n, (l n).variation ≪ m) :
    ∃ K : ℝ, ∀ n F, MeasurableSet F → ‖l n F‖ ≤ K := by
  sorry

end TuriMath.VitaliHahnSaks
