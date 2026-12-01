import Mathlib

/-!
# Vitali–Hahn–Saks theorem: statement A (Noether)

Source: Wikipedia, "Vitali–Hahn–Saks theorem", sections "Preliminaries" and
"Statement of the theorem" (quoted in TuriMath/vitali-hahn-saks-theorem#1).
Only the first two bullets (countable additivity and boundedness; absolute continuity).
-/

namespace TuriMath.VitaliHahnSaks.A

open MeasureTheory Filter Topology
open scoped ENNReal

universe u

/-- **Vitali–Hahn–Saks theorem** (bullets 1 and 2 of the source).

Mapping from the source quote to the Lean:
* "(S, 𝓑) a measurable space" — `S : Type u` with `[MeasurableSpace S]`; 𝓑 is the set of
  `MeasurableSet`s.
* "(λₙ)ₙ≥₁ a sequence of finite complex measures" — `l : ℕ → ComplexMeasure S`
  (`ComplexMeasure S = VectorMeasure S ℂ`: countably additive, ℂ-valued, `0` on `∅`).
  Indexed by `ℕ` from `0` instead of from `1`: a pure relabelling, "for all n ≥ 1" becomes `∀ n`.
* "lim_{n→∞} λₙ(B) exists in ℂ for every B ∈ 𝓑" — hypothesis
  `∀ B, MeasurableSet B → ∃ c : ℂ, Tendsto (fun n => l n B) atTop (𝓝 c)`.
* "λ(B) = lim λₙ(B); λ is countably additive and thus a finite complex measure" —
  `∃ L : ComplexMeasure S, ∀ B, MeasurableSet B → Tendsto (fun n => l n B) atTop (𝓝 (L B))`:
  there is a complex measure whose value on each measurable B is that limit (limits in ℂ are
  unique, so `L` is exactly the source's λ on 𝓑; `VectorMeasure` carries countable additivity).
  Off 𝓑 a `VectorMeasure` is `0` by convention; the source's λ is only defined on 𝓑.
* "‖λ‖_TV = |λ|(S), |λ|(B) = sup over partitions of B of Σ |λ(A)|" — Mathlib's
  `VectorMeasure.variation` (sup over finite measurable partitions of `‖λ(A)‖ₑ`; for a countably
  additive measure this equals the sup over countable partitions), applied to `Set.univ`.
* "sup_{n≥1} ‖λₙ‖_TV < ∞" — `⨆ n, (l n).variation Set.univ < ∞` in `ℝ≥0∞`.
* "‖λ‖_TV < ∞" — `L.variation Set.univ < ∞`.
* "m a finite measure on (S, 𝓑)" — `m : Measure S` with `IsFiniteMeasure m`, universally
  quantified; the example m in the quote is only an example, not a hypothesis.
* "λ ≪ m: |λ|(B) = 0 whenever m(B) = 0" — `ν.variation ≪ m` (`Measure.AbsolutelyContinuous`
  of the variation measure), exactly the source's definition via |λ|.
* "λₙ ≪ m for all n ≥ 1" — hypothesis `∀ n, (l n).variation ≪ m`.
* "Then λ ≪ m" — `L.variation ≪ m`.
* "for every ε > 0 there is a δ > 0 so that m(B) < δ implies |λₙ(B)| < ε uniformly for all n" —
  `∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ B, MeasurableSet B → m B < ENNReal.ofReal δ →
  ∀ n, ‖l n B‖ < ε`: one δ for all n (δ chosen before n). `|·|` on ℂ is `‖·‖`; `m B` is in
  `ℝ≥0∞`, compared with the real δ via `ENNReal.ofReal`.
-/
def Statement : Prop :=
  ∀ (S : Type u) [MeasurableSpace S] (l : ℕ → ComplexMeasure S),
    (∀ B : Set S, MeasurableSet B → ∃ c : ℂ, Tendsto (fun n => l n B) atTop (𝓝 c)) →
    ∃ L : ComplexMeasure S,
      (∀ B : Set S, MeasurableSet B → Tendsto (fun n => l n B) atTop (𝓝 (L B))) ∧
      -- Bullet 1: boundedness
      (⨆ n, (l n).variation Set.univ) < ∞ ∧
      L.variation Set.univ < ∞ ∧
      -- Bullet 2: absolute continuity
      (∀ m : Measure S, IsFiniteMeasure m → (∀ n, (l n).variation ≪ m) →
        L.variation ≪ m ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ B : Set S, MeasurableSet B → m B < ENNReal.ofReal δ → ∀ n, ‖l n B‖ < ε)

/-! ## Sanity section

Hypotheses of `Statement`: a measurable space `S`, a sequence `l` of complex measures whose values
converge on every measurable set, and (second bullet) a finite measure `m` with `(l n).variation ≪ m`
for all `n`. They can all hold at once: take `S = Bool` (discrete), `l n = 0` for all `n`, and
`m` the Dirac mass at `true`. Also a non-trivial witness: `l n` constant equal to a nonzero
complex measure (Dirac mass `1` at `true`), with `m` its own variation. -/

/-- All hypotheses hold together (trivial sequence). -/
example : ∃ (l : ℕ → ComplexMeasure Bool) (m : Measure Bool),
    (∀ B : Set Bool, MeasurableSet B → ∃ c : ℂ, Tendsto (fun n => l n B) atTop (𝓝 c)) ∧
    IsFiniteMeasure m ∧ (∀ n, (l n).variation ≪ m) := by
  refine ⟨fun _ => 0, Measure.dirac true, fun B _ => ⟨0, ?_⟩, inferInstance, fun n => ?_⟩
  · simp
  · simp [VectorMeasure.variation_zero]

/-- All hypotheses hold together with a nonzero constant sequence `l n = ν`, `m = |ν|`. -/
example : ∃ (l : ℕ → ComplexMeasure Bool) (m : Measure Bool),
    (∃ n B, l n B ≠ 0) ∧
    (∀ B : Set Bool, MeasurableSet B → ∃ c : ℂ, Tendsto (fun n => l n B) atTop (𝓝 c)) ∧
    IsFiniteMeasure m ∧ (∀ n, (l n).variation ≪ m) := by
  let ν : ComplexMeasure Bool := VectorMeasure.dirac true 1
  refine ⟨fun _ => ν, ν.variation, ⟨0, Set.univ, ?_⟩, fun B _ => ⟨ν B, tendsto_const_nhds⟩,
    inferInstance, fun n => Measure.AbsolutelyContinuous.rfl⟩
  simp [ν]

end TuriMath.VitaliHahnSaks.A
