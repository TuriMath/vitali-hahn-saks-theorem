import Mathlib
import Theorems.VitaliHahnSaks.Baire

/-! # Vitali–Hahn–Saks: uniform boundedness (Euler) -/

open MeasureTheory Filter Topology
open scoped ENNReal

universe u

namespace TuriMath.VitaliHahnSaks

variable {S : Type u} [MeasurableSpace S]

/-- A measurable-set bound valid for all `n` and all measurable subsets of `E`. -/
def Good (l : ℕ → ComplexMeasure S) (E : Set S) : Prop :=
  ∃ K : ℝ, ∀ n F, MeasurableSet F → F ⊆ E → ‖l n F‖ ≤ K

lemma good_union (l : ℕ → ComplexMeasure S) {E₁ E₂ : Set S} (h₁ : Good l E₁) (h₂ : Good l E₂)
    (hE₁ : MeasurableSet E₁) : Good l (E₁ ∪ E₂) := by
  obtain ⟨K₁, hK₁⟩ := h₁
  obtain ⟨K₂, hK₂⟩ := h₂
  refine ⟨K₁ + K₂, fun n F hF hFE => ?_⟩
  have hsplit : F = (F ∩ E₁) ∪ (F \ E₁) := (Set.inter_union_sdiff F E₁).symm
  have hdisj : Disjoint (F ∩ E₁) (F \ E₁) := Set.disjoint_sdiff_right.mono_left Set.inter_subset_right
  have hm1 : MeasurableSet (F ∩ E₁) := hF.inter hE₁
  have hm2 : MeasurableSet (F \ E₁) := hF.diff hE₁
  have h1 := hK₁ n (F ∩ E₁) hm1 Set.inter_subset_right
  have h2 : ‖l n (F \ E₁)‖ ≤ K₂ := hK₂ n _ hm2 (by
    intro x hx
    rcases hFE hx.1 with h | h
    · exact absurd h hx.2
    · exact h)
  calc ‖l n F‖ = ‖l n ((F ∩ E₁) ∪ (F \ E₁))‖ := by rw [← hsplit]
    _ = ‖l n (F ∩ E₁) + l n (F \ E₁)‖ := by rw [VectorMeasure.of_union hdisj hm1 hm2]
    _ ≤ K₁ + K₂ := (norm_add_le _ _).trans (add_le_add h1 h2)

lemma good_small (l : ℕ → ComplexMeasure S) (m : Measure S) (δ : ℝ)
    (hsmall : ∀ B : Set S, MeasurableSet B → m B < ENNReal.ofReal δ → ∀ n, ‖l n B‖ < 1)
    (E : Set S) (hE : m E < ENNReal.ofReal δ) : Good l E :=
  ⟨1, fun n F hF hFE => (hsmall F hF ((measure_mono hFE).trans_lt hE) n).le⟩

lemma good_indiv (l : ℕ → ComplexMeasure S)
    (hconv : ∀ B : Set S, MeasurableSet B → ∃ c : ℂ, Tendsto (fun n => l n B) atTop (𝓝 c))
    (m : Measure S) (δ : ℝ)
    (hsmall : ∀ B : Set S, MeasurableSet B → m B < ENNReal.ofReal δ → ∀ n, ‖l n B‖ < 1)
    (E : Set S) (hE : MeasurableSet E)
    (hind : ∀ F, F ⊆ E → MeasurableSet F → m F < ENNReal.ofReal δ ∨ m (E \ F) < ENNReal.ofReal δ) :
    Good l E := by
  obtain ⟨c, hc⟩ := hconv E hE
  obtain ⟨M, hM⟩ := hc.norm.bddAbove_range
  have hM' : ∀ n, ‖l n E‖ ≤ M := fun n => hM ⟨n, rfl⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' 0)
  refine ⟨M + 1, fun n F hF hFE => ?_⟩
  rcases hind F hFE hF with h | h
  · linarith [hsmall F hF h n]
  · have hd : MeasurableSet (E \ F) := hE.diff hF
    have hdisj : Disjoint F (E \ F) := Set.disjoint_sdiff_right
    have hu : F ∪ (E \ F) = E := Set.union_sdiff_cancel hFE
    have hadd : l n E = l n F + l n (E \ F) := by
      rw [← VectorMeasure.of_union hdisj hF hd, hu]
    have h1 := hsmall _ hd h n
    have : l n F = l n E - l n (E \ F) := by rw [hadd]; ring
    rw [this]
    calc ‖l n E - l n (E \ F)‖ ≤ ‖l n E‖ + ‖l n (E \ F)‖ := norm_sub_le _ _
      _ ≤ M + 1 := add_le_add (hM' n) h1.le

lemma good_of_measure_le (l : ℕ → ComplexMeasure S)
    (hconv : ∀ B : Set S, MeasurableSet B → ∃ c : ℂ, Tendsto (fun n => l n B) atTop (𝓝 c))
    (m : Measure S) [IsFiniteMeasure m] (δ : ℝ)
    (hsmall : ∀ B : Set S, MeasurableSet B → m B < ENNReal.ofReal δ → ∀ n, ‖l n B‖ < 1)
    (hδ : 0 < δ) :
    ∀ N : ℕ, ∀ E : Set S, MeasurableSet E → m E ≤ (N : ℝ≥0∞) * ENNReal.ofReal δ → Good l E := by
  intro N
  induction N with
  | zero =>
    intro E hE hm
    refine good_small l m δ hsmall E ?_
    simp at hm
    rw [hm]; simpa using hδ
  | succ N ih =>
    intro E hE hm
    by_cases hs : m E < ENNReal.ofReal δ
    · exact good_small l m δ hsmall E hs
    by_cases hi : ∀ F, F ⊆ E → MeasurableSet F →
        m F < ENNReal.ofReal δ ∨ m (E \ F) < ENNReal.ofReal δ
    · exact good_indiv l hconv m δ hsmall E hE hi
    push Not at hi
    obtain ⟨F, hFE, hF, h1, h2⟩ := hi
    have hsum : m F + m (E \ F) = m E := by
      rw [measure_add_sdiff hF.nullMeasurableSet E, Set.union_eq_self_of_subset_left hFE]
    have hd : MeasurableSet (E \ F) := hE.diff hF
    have hδt : ENNReal.ofReal δ ≠ ⊤ := ENNReal.ofReal_ne_top
    have hm' : m (E \ F) ≤ (N : ℝ≥0∞) * ENNReal.ofReal δ := by
      have : m (E \ F) + ENNReal.ofReal δ ≤ (N : ℝ≥0∞) * ENNReal.ofReal δ + ENNReal.ofReal δ := by
        calc m (E \ F) + ENNReal.ofReal δ ≤ m (E \ F) + m F := by gcongr
          _ = m E := by rw [add_comm]; exact hsum
          _ ≤ _ := by
            refine hm.trans (le_of_eq ?_)
            push_cast; ring
      exact (ENNReal.add_le_add_iff_right hδt).1 this
    have hm'' : m F ≤ (N : ℝ≥0∞) * ENNReal.ofReal δ := by
      have : m F + ENNReal.ofReal δ ≤ (N : ℝ≥0∞) * ENNReal.ofReal δ + ENNReal.ofReal δ := by
        calc m F + ENNReal.ofReal δ ≤ m F + m (E \ F) := by gcongr
          _ = m E := hsum
          _ ≤ _ := by
            refine hm.trans (le_of_eq ?_)
            push_cast; ring
      exact (ENNReal.add_le_add_iff_right hδt).1 this
    have hu : F ∪ (E \ F) = E := Set.union_sdiff_cancel hFE
    rw [← hu]
    exact good_union l (ih F hF hm'') (ih _ hd hm') hF

/-- Uniform bound `‖λ_n F‖ ≤ K` for all `n` and measurable `F`, given convergence and a finite
dominating measure.  Proof: by `uac` small sets (m < δ) are bounded by 1; split `S` into finitely
many pieces, each of `m`-measure `< δ` or `δ`-indivisible (every measurable subset or its
complement in the piece has `m < δ`); on an indivisible piece `E`, a subset `F` has either
`m F < δ` or `m (E \ F) < δ`, so `‖λ_n F‖ ≤ sup_n ‖λ_n E‖ + 1`, finite since `(λ_n E)` converges. -/
lemma exists_uniform_bound (l : ℕ → ComplexMeasure S)
    (hconv : ∀ B : Set S, MeasurableSet B → ∃ c : ℂ, Tendsto (fun n => l n B) atTop (𝓝 c))
    (m : Measure S) [IsFiniteMeasure m] (hac : ∀ n, (l n).variation ≪ m) :
    ∃ K : ℝ, ∀ n F, MeasurableSet F → ‖l n F‖ ≤ K := by
  obtain ⟨δ, hδ, hsmall⟩ := uac l hconv m hac 1 one_pos
  set N : ℕ := ⌈(m Set.univ).toReal / δ⌉₊ with hN
  have hle : m Set.univ ≤ (N : ℝ≥0∞) * ENNReal.ofReal δ := by
    have h1 : (m Set.univ).toReal ≤ N * δ := by
      have := Nat.le_ceil ((m Set.univ).toReal / δ)
      rw [div_le_iff₀ hδ] at this
      exact this
    calc m Set.univ = ENNReal.ofReal (m Set.univ).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (N * δ) := ENNReal.ofReal_le_ofReal h1
      _ = (N : ℝ≥0∞) * ENNReal.ofReal δ := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
  obtain ⟨K, hK⟩ := good_of_measure_le l hconv m δ hsmall hδ N Set.univ MeasurableSet.univ hle
  exact ⟨K, fun n F hF => hK n F hF (Set.subset_univ _)⟩

end TuriMath.VitaliHahnSaks
