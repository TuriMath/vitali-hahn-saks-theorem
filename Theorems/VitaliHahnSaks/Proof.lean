import Mathlib
import Theorems.VitaliHahnSaks.A
import Theorems.VitaliHahnSaks.Basics
import Theorems.VitaliHahnSaks.Baire
import Theorems.VitaliHahnSaks.Bounded

/-!
# Vitali–Hahn–Saks theorem: proof of statement A (Euler)

Plan.  Take a finite measure `m₀` dominating all `|λₙ|` (`exists_dominating`).  The Baire step
(`uac`) gives uniform absolute continuity w.r.t. `m₀`, and `exists_uniform_bound` a uniform bound
`‖λₙ F‖ ≤ K`.  The limit set function `L` is then countably additive because tails of a disjoint
union have small `m₀`-measure, uniformly in `n`; `|λₙ|`, `|L|` are bounded by `4K`.
The absolute-continuity bullet applies `uac` to the given `m`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

universe u

namespace TuriMath.VitaliHahnSaks

theorem main : A.Statement.{u} := by
  intro S _ l hconv
  classical
  obtain ⟨m0, hm0f, hm0⟩ := exists_dominating l
  obtain ⟨K, hK⟩ := exists_uniform_bound l hconv m0 hm0
  set lim : Set S → ℂ := fun B => limUnder atTop (fun n => l n B) with hlimdef
  have hlimT : ∀ B, MeasurableSet B → Tendsto (fun n => l n B) atTop (𝓝 (lim B)) :=
    fun B hB => tendsto_nhds_limUnder (hconv B hB)
  have hlimK : ∀ B, MeasurableSet B → ‖lim B‖ ≤ K := fun B hB =>
    le_of_tendsto ((hlimT B hB).norm) (Eventually.of_forall fun n => hK n B hB)
  have hlim_empty : lim ∅ = 0 := by
    have := hlimT ∅ MeasurableSet.empty
    simp only [VectorMeasure.empty] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  have hlim_union : ∀ X Y, MeasurableSet X → MeasurableSet Y → Disjoint X Y →
      lim (X ∪ Y) = lim X + lim Y := by
    intro X Y hX hY hXY
    have h1 := hlimT (X ∪ Y) (hX.union hY)
    have h2 := (hlimT X hX).add (hlimT Y hY)
    have h3 : (fun n => l n (X ∪ Y)) = fun n => l n X + l n Y :=
      funext fun n => VectorMeasure.of_union hXY hX hY
    rw [h3] at h1
    exact tendsto_nhds_unique h1 h2
  have hlim_fin : ∀ (s : Finset ℕ) (A : ℕ → Set S), (∀ i, MeasurableSet (A i)) →
      Pairwise (Function.onFun Disjoint A) →
      lim (⋃ i ∈ s, A i) = ∑ i ∈ s, lim (A i) := by
    intro s A hA hd
    induction s using Finset.induction_on with
    | empty => simp [hlim_empty]
    | insert a s ha ih =>
      have hsm : MeasurableSet (⋃ i ∈ s, A i) :=
        MeasurableSet.biUnion s.countable_toSet fun i _ => hA i
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha,
        hlim_union _ _ (hA a) hsm, ih]
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hd (by rintro rfl; exact ha hi)
  -- the limit as a complex measure
  let L : ComplexMeasure S :=
    { measureOf' := fun B => if MeasurableSet B then lim B else 0
      empty' := by simp [hlim_empty]
      not_measurable' := fun i hi => by simp [hi]
      m_iUnion' := fun A hA hd => by
        simp only [hA, MeasurableSet.iUnion hA, ite_true]
        rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨δ, hδ, hδ'⟩ := uac l hconv m0 hm0 (ε / 2) (by positivity)
        have hsum : ∑' i, m0 (A i) ≠ ⊤ := by
          rw [← measure_iUnion hd hA]
          exact measure_ne_top _ _
        have ht := ENNReal.tendsto_tsum_compl_atTop_zero hsum
        obtain ⟨s0, hs0⟩ := (Filter.eventually_atTop.1
          ((tendsto_order.1 ht).2 (ENNReal.ofReal δ) (by simpa using hδ)))
        refine ⟨s0, fun s hs => ?_⟩
        have hAs : MeasurableSet (⋃ i ∈ s, A i) :=
          MeasurableSet.biUnion s.countable_toSet fun i _ => hA i
        set U : Set S := ⋃ i : {i // i ∉ s}, A i with hU
        have hUm : MeasurableSet U := MeasurableSet.iUnion fun i => hA i
        have hUd : Pairwise (Function.onFun Disjoint fun i : {i // i ∉ s} => A i) :=
          fun i j hij => hd (fun h => hij (Subtype.ext h))
        have hmU : m0 U < ENNReal.ofReal δ := by
          rw [hU, measure_iUnion hUd (fun i => hA i)]
          exact hs0 s hs
        have hsplit : (⋃ i, A i) = (⋃ i ∈ s, A i) ∪ U := by
          ext x
          simp only [Set.mem_iUnion, Set.mem_union, hU]
          constructor
          · rintro ⟨i, hi⟩
            by_cases his : i ∈ s
            · exact Or.inl ⟨i, his, hi⟩
            · exact Or.inr ⟨⟨i, his⟩, hi⟩
          · rintro (⟨i, _, hi⟩ | ⟨i, hi⟩)
            · exact ⟨i, hi⟩
            · exact ⟨i, hi⟩
        have hdisj : Disjoint (⋃ i ∈ s, A i) U := by
          rw [hU, Set.disjoint_iUnion_right]
          intro j
          rw [Set.disjoint_iUnion₂_left]
          intro i hi
          exact hd (by rintro rfl; exact j.2 hi)
        have hlU : ‖lim U‖ ≤ ε / 2 := by
          refine le_of_tendsto ((hlimT U hUm).norm) (Eventually.of_forall fun n => ?_)
          exact (hδ' U hUm hmU n).le
        rw [Complex.dist_eq]
        have : lim (⋃ i, A i) = ∑ i ∈ s, lim (A i) + lim U := by
          rw [hsplit, hlim_union _ _ hAs hUm hdisj, hlim_fin s A hA hd]
        rw [this]
        have : ∑ i ∈ s, lim (A i) - (∑ i ∈ s, lim (A i) + lim U) = -lim U := by ring
        rw [this, norm_neg]
        linarith }
  have hLapp : ∀ B, MeasurableSet B → L B = lim B := by
    intro B hB
    show (if MeasurableSet B then lim B else 0) = lim B
    simp [hB]
  have hLK : ∀ B, MeasurableSet B → ‖L B‖ ≤ K := by
    intro B hB; rw [hLapp B hB]; exact hlimK B hB
  refine ⟨L, fun B hB => ?_, ?_, ?_, ?_⟩
  · rw [hLapp B hB]; exact hlimT B hB
  · have : ⨆ n, (l n).variation Set.univ ≤ ENNReal.ofReal (4 * K) :=
      iSup_le fun n => variation_le_of_norm_le (l n) K (fun F hF => hK n F hF)
    exact this.trans_lt ENNReal.ofReal_lt_top
  · exact (variation_le_of_norm_le L K hLK).trans_lt ENNReal.ofReal_lt_top
  · intro m hmf hac
    refine ⟨(var_ac_iff L m).2 fun B hB hB0 => ?_, fun ε hε => uac l hconv m hac ε hε⟩
    rw [hLapp B hB]
    have h0 : ∀ n, l n B = 0 := fun n => (var_ac_iff (l n) m).1 (hac n) B hB hB0
    exact tendsto_nhds_unique (hlimT B hB) (by simp [h0])

end TuriMath.VitaliHahnSaks
