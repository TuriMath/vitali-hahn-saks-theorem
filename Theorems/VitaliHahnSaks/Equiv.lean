import Mathlib
import Theorems.VitaliHahnSaks.A
import Theorems.VitaliHahnSaks.B

/-!
# Vitali–Hahn–Saks: statements A and B are equivalent (Euler)

Each direction takes the other statement as a hypothesis and translates its conclusions:
Mathlib's `variation` finiteness ↔ the finite-sum bound; `variation ≪ m` ↔ vanishing on
measurable `m`-null sets; `∃ L : ComplexMeasure` ↔ countable additivity of `limUnder`.
-/

open MeasureTheory Filter Topology

universe u

namespace TuriMath.VitaliHahnSaks

section Helpers

variable {S : Type u} [MeasurableSpace S]

/-- A finite-sum bound over `Fin k` families bounds the variation. -/
lemma var_le_of_bound (μ : ComplexMeasure S) (C : ℝ)
    (h : ∀ (k : ℕ) (A : Fin k → Set S), (∀ i, MeasurableSet (A i)) →
      Pairwise (Function.onFun Disjoint A) → ∑ i, ‖μ (A i)‖ ≤ C) :
    μ.variation Set.univ ≤ ENNReal.ofReal C := by
  by_contra hlt
  push Not at hlt
  obtain ⟨P, -, hdisj, hmeas, hlt⟩ :=
    VectorMeasure.exists_lt_sum_of_lt_variation μ MeasurableSet.univ hlt
  let e := P.equivFin
  have hd : Pairwise (Function.onFun Disjoint (fun i : Fin P.card => ((e.symm i : P) : Set S))) := by
    intro i j hij
    have hne : ((e.symm i : P) : Set S) ≠ ((e.symm j : P) : Set S) := by
      intro heq
      exact hij (e.symm.injective (Subtype.ext heq))
    exact hdisj (e.symm i).2 (e.symm j).2 hne
  have hb := h P.card (fun i => ((e.symm i : P) : Set S)) (fun i => hmeas _ (e.symm i).2) hd
  have hsum : ∑ i : Fin P.card, ‖μ ((e.symm i : P) : Set S)‖ = ∑ p ∈ P, ‖μ p‖ := by
    rw [Equiv.sum_comp e.symm (fun p : P => ‖μ (p : Set S)‖)]
    exact Finset.sum_coe_sort P (fun p => ‖μ p‖)
  rw [hsum] at hb
  have : ∑ p ∈ P, ‖μ p‖ₑ = ENNReal.ofReal (∑ p ∈ P, ‖μ p‖) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    simp [ofReal_norm]
  rw [this] at hlt
  exact absurd (ENNReal.ofReal_le_ofReal hb) (not_le.mpr hlt)

/-- Finite variation gives the finite-sum bound. -/
lemma sum_le_of_var_ne_top (μ : ComplexMeasure S) (hμ : μ.variation Set.univ ≠ ⊤)
    (k : ℕ) (A : Fin k → Set S) (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) :
    ∑ i, ‖μ (A i)‖ ≤ (μ.variation Set.univ).toReal := by
  classical
  rw [← ENNReal.ofReal_le_iff_le_toReal hμ]
  have h1 : ENNReal.ofReal (∑ i, ‖μ (A i)‖) = ∑ i, ‖μ (A i)‖ₑ := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    simp [ofReal_norm]
  rw [h1]
  let F : Finset (Fin k) := Finset.univ.filter fun i => A i ≠ ∅
  have hinj : Set.InjOn A (F : Set (Fin k)) := by
    intro i hi j hj hij
    by_contra hne
    have := hd hne
    rw [Function.onFun, hij, disjoint_self] at this
    simp only [F, Finset.coe_filter, Set.mem_ofPred_eq] at hj
    exact hj.2 this
  have h2 : ∑ i, ‖μ (A i)‖ₑ = ∑ p ∈ F.image A, ‖μ p‖ₑ := by
    rw [Finset.sum_image hinj]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have : A i = ∅ := by simpa [F] using hi
    simp [this]
  rw [h2]
  apply VectorMeasure.le_variation μ MeasurableSet.univ
  · intro t _; exact Set.subset_univ _
  · intro a ha b hb hab
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨j, hj, rfl⟩ := hb
    exact hd (fun h => hab (by rw [h]))

/-- Absolute continuity of the variation ↔ vanishing on measurable `m`-null sets. -/
lemma var_ac_iff (μ : ComplexMeasure S) (m : Measure S) :
    μ.variation ≪ m ↔ ∀ B, MeasurableSet B → m B = 0 → μ B = 0 := by
  constructor
  · intro h B hB hm
    have h0 := h hm
    have := VectorMeasure.eNorm_measure_le_variation μ B
    rw [h0] at this
    simpa using this
  · intro h s hs
    have ht := measurableSet_toMeasurable m s
    have hm0 : m (toMeasurable m s) = 0 := by rwa [measure_toMeasurable]
    have : μ.variation (toMeasurable m s) ≤ (0 : Measure S) (toMeasurable m s) := by
      apply VectorMeasure.variation_apply_le_of_forall_eNorm_le ht
      intro E hE hsub
      have : m E = 0 := measure_mono_null hsub hm0
      simp [h E hE this]
    have h0 : μ.variation (toMeasurable m s) = 0 := by simpa using this
    exact measure_mono_null (subset_toMeasurable m s) h0

end Helpers

theorem equiv : A.Statement.{u} ↔ B.Statement.{u} := by
  constructor
  · intro hA S _ μs hconv
    obtain ⟨L, hL, hvar, hLvar, hm⟩ := hA S μs hconv
    have hlim : ∀ B, MeasurableSet B → limUnder atTop (fun n => μs n B) = L B :=
      fun B hB => (hL B hB).limUnder_eq
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro A hA hd
      have := L.m_iUnion hA hd
      beta_reduce
      rw [hlim _ (MeasurableSet.iUnion hA)]
      have hf : (fun i => limUnder atTop (fun n => μs n (A i))) = fun i => L (A i) :=
        funext fun i => hlim (A i) (hA i)
      rw [hf]
      exact this
    · refine ⟨(⨆ n, (μs n).variation Set.univ).toReal, fun n k A hA hd => ?_⟩
      refine (sum_le_of_var_ne_top (μs n) ?_ k A hA hd).trans ?_
      · exact ne_top_of_le_ne_top hvar.ne (le_iSup (fun n => (μs n).variation Set.univ) n)
      · exact ENNReal.toReal_mono hvar.ne (le_iSup (fun n => (μs n).variation Set.univ) n)
    · refine ⟨(L.variation Set.univ).toReal, fun k A hA hd => ?_⟩
      simp only [fun i => hlim (A i) (hA i)]
      exact sum_le_of_var_ne_top L hLvar.ne k A hA hd
    · intro m hmf hmB
      have hac : ∀ n, (μs n).variation ≪ m := fun n => (var_ac_iff _ _).2 (hmB n)
      obtain ⟨hLm, hδ⟩ := hm m hmf hac
      refine ⟨fun B hB hB0 => ?_, hδ⟩
      beta_reduce
      rw [hlim B hB]
      exact (var_ac_iff L m).1 hLm B hB hB0
  · intro hB S _ μs hconv
    obtain ⟨hadd, ⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩, hm⟩ := hB S μs hconv
    classical
    set lim : Set S → ℂ := fun B => limUnder atTop (fun n => μs n B) with hlimdef
    let L : ComplexMeasure S :=
      { measureOf' := fun B => if MeasurableSet B then lim B else 0
        empty' := by
          simp only [MeasurableSet.empty, ite_true, hlimdef]
          simp only [VectorMeasure.empty]
          exact (tendsto_const_nhds (x := (0:ℂ))).limUnder_eq
        not_measurable' := fun i hi => by simp [hi]
        m_iUnion' := fun f hf hd => by
          simp only [hf, MeasurableSet.iUnion hf, ite_true]
          exact hadd f hf hd }
    have hLapp : ∀ B, MeasurableSet B → L B = lim B := by
      intro B hB
      show (if MeasurableSet B then lim B else 0) = lim B
      simp [hB]
    refine ⟨L, fun B hB => ?_, ?_, ?_, ?_⟩
    · rw [hLapp B hB]
      exact tendsto_nhds_limUnder (hconv B hB)
    · have : ⨆ n, (μs n).variation Set.univ ≤ ENNReal.ofReal C₁ :=
        iSup_le fun n => var_le_of_bound (μs n) C₁ (fun k A hA hd => hC₁ n k A hA hd)
      exact this.trans_lt ENNReal.ofReal_lt_top
    · have : L.variation Set.univ ≤ ENNReal.ofReal C₂ := by
        apply var_le_of_bound L C₂
        intro k A hA hd
        simp only [fun i => hLapp (A i) (hA i)]
        exact hC₂ k A hA hd
      exact this.trans_lt ENNReal.ofReal_lt_top
    · intro m hmf hac
      have hmB : ∀ n B, MeasurableSet B → m B = 0 → μs n B = 0 :=
        fun n => (var_ac_iff _ _).1 (hac n)
      obtain ⟨hLm, hδ⟩ := hm m hmf hmB
      refine ⟨(var_ac_iff L m).2 fun B hB hB0 => ?_, hδ⟩
      rw [hLapp B hB]
      exact hLm B hB hB0

end TuriMath.VitaliHahnSaks
