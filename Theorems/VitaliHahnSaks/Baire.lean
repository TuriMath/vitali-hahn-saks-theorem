import Mathlib
import Theorems.VitaliHahnSaks.Basics

/-! # Vitali–Hahn–Saks: the Baire category step (Euler) -/

open MeasureTheory Filter Topology
open scoped ENNReal symmDiff

universe u

namespace TuriMath.VitaliHahnSaks

variable {S : Type u} [MeasurableSpace S]

section Aux

variable (m : Measure S) [IsFiniteMeasure m]

/-- Indicator class of a measurable set in `L¹(m)`. -/
noncomputable def phi (s : Set S) (hs : MeasurableSet s) : Lp ℝ 1 m :=
  indicatorConstLp 1 hs (measure_ne_top m s) (1 : ℝ)

/-- Classes of indicators of measurable sets. -/
def Ind : Set (Lp ℝ 1 m) := {f | ∃ s, ∃ hs : MeasurableSet s, f = phi m s hs}

lemma dist_phi {s t : Set S} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    dist (phi m s hs) (phi m t ht) = (m (s ∆ t)).toReal := by
  unfold phi
  rw [dist_indicatorConstLp_eq_norm, norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
  simp [measureReal_def]

lemma isClosed_Ind : IsClosed (Ind m) := by
  refine isClosed_of_closure_subset fun f hf => ?_
  rw [mem_closure_iff_seq_limit] at hf
  obtain ⟨u, hu, hlim⟩ := hf
  choose s hs hu' using hu
  have hm := tendstoInMeasure_of_tendsto_Lp (μ := m) hlim
  obtain ⟨ns, -, hae⟩ := hm.exists_seq_tendsto_ae
  have hmem : ∀ᵐ x ∂m, ∀ i, (u i) x = 0 ∨ (u i) x = 1 := by
    rw [ae_all_iff]; intro i
    have e : (u i : S → ℝ) =ᵐ[m] (s i).indicator fun _ => (1 : ℝ) := by
      rw [hu' i]; exact indicatorConstLp_coeFn
    filter_upwards [e] with x hx
    rw [hx]
    by_cases h : x ∈ s i <;> simp [h]
  have hf01 : ∀ᵐ x ∂m, f x = 0 ∨ f x = 1 := by
    filter_upwards [hae, hmem] with x hx hx'
    have : f x ∈ ({0, 1} : Set ℝ) :=
      (Set.toFinite ({0, 1} : Set ℝ)).isClosed.mem_of_tendsto hx
        (Eventually.of_forall fun i => by simpa using hx' (ns i))
    simpa using this
  have hs0 : MeasurableSet {x | f x = 1} :=
    (Lp.stronglyMeasurable f).measurable (measurableSet_singleton (1 : ℝ))
  refine ⟨{x | f x = 1}, hs0, ?_⟩
  apply Lp.ext
  have e : (phi m {x | f x = 1} hs0 : S → ℝ) =ᵐ[m] ({x | f x = 1}).indicator fun _ => (1 : ℝ) :=
    indicatorConstLp_coeFn
  filter_upwards [e, hf01] with x hx hx'
  rw [hx]
  by_cases h : f x = 1
  · simp [h]
  · have : f x = 0 := hx'.resolve_right h
    simp [h, this]

end Aux

section Main

variable (l : ℕ → ComplexMeasure S) (m : Measure S) [IsFiniteMeasure m]

/-- Representing set of a point of `Ind m`. -/
noncomputable def rep (x : Ind m) : Set S := x.2.choose

lemma rep_meas (x : Ind m) : MeasurableSet (rep m x) := x.2.choose_spec.choose

lemma rep_eq (x : Ind m) : (x : Lp ℝ 1 m) = phi m (rep m x) (rep_meas m x) :=
  x.2.choose_spec.choose_spec

/-- The point of `Ind m` given by a measurable set. -/
noncomputable def pt (t : Set S) (ht : MeasurableSet t) : Ind m := ⟨phi m t ht, t, ht, rfl⟩

lemma dist_pt (t : Set S) (ht : MeasurableSet t) (x : Ind m) :
    dist (pt m t ht) x = (m (t ∆ rep m x)).toReal := by
  rw [Subtype.dist_eq]
  show dist (phi m t ht) (x : Lp ℝ 1 m) = _
  rw [rep_eq m x, dist_phi]

lemma dist_pts (x y : Ind m) :
    dist x y = (m (rep m x ∆ rep m y)).toReal := by
  rw [Subtype.dist_eq, rep_eq m x, rep_eq m y, dist_phi]

/-- Additivity decomposition of a difference. -/
lemma sub_eq_diff (ν : ComplexMeasure S) {s t : Set S} (hs : MeasurableSet s)
    (ht : MeasurableSet t) : ν s - ν t = ν (s \ t) - ν (t \ s) := by
  have h1 : ν s = ν (s ∩ t) + ν (s \ t) := by
    have hd : Disjoint (s ∩ t) (s \ t) := Set.disjoint_left.2 fun x hx hx' => hx'.2 hx.2
    rw [← VectorMeasure.of_union hd (hs.inter ht) (hs.diff ht)]
    congr 1; ext x; simp
  have h2 : ν t = ν (s ∩ t) + ν (t \ s) := by
    have hd : Disjoint (s ∩ t) (t \ s) := Set.disjoint_left.2 fun x hx hx' => hx'.2 hx.1
    rw [← VectorMeasure.of_union hd (hs.inter ht) (ht.diff hs)]
    congr 1; ext x; simp; tauto
  rw [h1, h2]; ring

lemma norm_sub_lt (ν : ComplexMeasure S) {s t : Set S} (hs : MeasurableSet s)
    (ht : MeasurableSet t) {δ ε : ℝ}
    (hδ : ∀ B : Set S, MeasurableSet B → m B < ENNReal.ofReal δ → ‖ν B‖ < ε)
    (h : m (s ∆ t) < ENNReal.ofReal δ) : ‖ν s - ν t‖ < 2 * ε := by
  rw [sub_eq_diff ν hs ht]
  have h1 := hδ (s \ t) (hs.diff ht)
    (lt_of_le_of_lt (measure_mono (fun x hx => Set.mem_symmDiff.2 (Or.inl hx))) h)
  have h2 := hδ (t \ s) (ht.diff hs)
    (lt_of_le_of_lt (measure_mono (fun x hx => Set.mem_symmDiff.2 (Or.inr hx))) h)
  calc ‖ν (s \ t) - ν (t \ s)‖ ≤ ‖ν (s \ t)‖ + ‖ν (t \ s)‖ := norm_sub_le _ _
    _ < 2 * ε := by linarith

variable {m} in
lemma eq_of_phi_eq (hac : ∀ n, (l n).variation ≪ m) {s t : Set S} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (h : phi m s hs = phi m t ht) (n : ℕ) : l n s = l n t := by
  have h' : s =ᵐ[m] t := (indicatorConstLp_inj hs (measure_ne_top m s) ht (measure_ne_top m t)
    (c := (1 : ℝ)) one_ne_zero).1 h
  have h0 := (var_ac_iff (l n) m).1 (hac n)
  have a1 : l n (s \ t) = 0 := h0 _ (hs.diff ht) (ae_eq_set.1 h').1
  have a2 : l n (t \ s) = 0 := h0 _ (ht.diff hs) (ae_eq_set.1 h').2
  have := sub_eq_diff (l n) hs ht
  rw [a1, a2] at this
  simpa [sub_eq_zero] using this

/-- The value of `λ_n` at a point of `Ind m`. -/
noncomputable def Lam (n : ℕ) (x : Ind m) : ℂ := l n (rep m x)

lemma Lam_pt (hac : ∀ n, (l n).variation ≪ m) (n : ℕ) (t : Set S) (ht : MeasurableSet t) :
    Lam l m n (pt m t ht) = l n t := by
  have := eq_of_phi_eq l hac (rep_meas m (pt m t ht)) ht (rep_eq m (pt m t ht)).symm n
  exact this

lemma continuous_Lam (hac : ∀ n, (l n).variation ≪ m) (n : ℕ) : Continuous (Lam l m n) := by
  rw [Metric.continuous_iff]
  intro b ε hε
  obtain ⟨δ, hδ, hδ'⟩ := eps_delta (l n) m (hac n) (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun a ha => ?_⟩
  rw [dist_pts] at ha
  have hlt : m (rep m a ∆ rep m b) < ENNReal.ofReal δ :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).2 ha
  have := norm_sub_lt m (l n) (rep_meas m a) (rep_meas m b) hδ' hlt
  rw [Complex.dist_eq]
  unfold Lam
  linarith

lemma exists_delta_fin (ε : ℝ)
    (h : ∀ j, ∃ δ : ℝ, 0 < δ ∧ ∀ B : Set S, MeasurableSet B → m B < ENNReal.ofReal δ →
      ‖l j B‖ < ε) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j < k, ∀ B : Set S, MeasurableSet B → m B < ENNReal.ofReal δ →
      ‖l j B‖ < ε := by
  induction k with
  | zero => exact ⟨1, one_pos, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨δ1, h1, h1'⟩ := ih
    obtain ⟨δ2, h2, h2'⟩ := h k
    refine ⟨min δ1 δ2, lt_min h1 h2, fun j hj B hB hm => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact h1' j hj B hB (lt_of_lt_of_le hm (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    · exact h2' B hB (lt_of_lt_of_le hm (ENNReal.ofReal_le_ofReal (min_le_right _ _)))

end Main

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
  classical
  haveI : CompleteSpace (Ind m) := (isClosed_Ind m).completeSpace_coe
  haveI : Nonempty (Ind m) := ⟨pt m ∅ MeasurableSet.empty⟩
  set ε' := ε / 4 with hε'
  have hε'0 : 0 < ε' := by positivity
  let F : ℕ → Set (Ind m) := fun k =>
    {x | ∀ n, k ≤ n → ∀ p, k ≤ p → ‖Lam l m n x - Lam l m p x‖ ≤ ε'}
  have hclosed : ∀ k, IsClosed (F k) := by
    intro k
    simp only [F, Set.setOf_forall]
    refine isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_iInter fun p =>
      isClosed_iInter fun _ => ?_
    exact isClosed_le (((continuous_Lam l m hac n).sub (continuous_Lam l m hac p)).norm)
      continuous_const
  have hcover : ⋃ k, F k = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨c, hc⟩ := hconv (rep m x) (rep_meas m x)
    obtain ⟨k, hk⟩ := Metric.cauchySeq_iff.1 hc.cauchySeq ε' hε'0
    refine Set.mem_iUnion.2 ⟨k, fun n hn p hp => ?_⟩
    have := hk n hn p hp
    rw [dist_eq_norm] at this
    exact this.le
  obtain ⟨k, x0, hx0⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx0)
  -- key: sets near `rep x0` are in the ball
  have hnear : ∀ t (ht : MeasurableSet t), m (t ∆ rep m x0) < ENNReal.ofReal r →
      ∀ n, k ≤ n → ∀ p, k ≤ p → ‖l n t - l p t‖ ≤ ε' := by
    intro t ht h n hn p hp
    have hd : dist (pt m t ht) x0 < r := by
      rw [dist_pt]
      exact (ENNReal.toReal_lt_of_lt_ofReal h)
    have := hball hd n hn p hp
    rwa [Lam_pt l m hac n t ht, Lam_pt l m hac p t ht] at this
  obtain ⟨δ1, hδ1, hδ1'⟩ := exists_delta_fin l m ε' (fun j => eps_delta (l j) m (hac j) ε' hε'0)
    (k + 1)
  refine ⟨min r δ1, lt_min hr hδ1, fun B hB hm n => ?_⟩
  have hmr : m B < ENNReal.ofReal r :=
    lt_of_lt_of_le hm (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hm1 : m B < ENNReal.ofReal δ1 :=
    lt_of_lt_of_le hm (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  by_cases hnk : n < k + 1
  · exact lt_of_lt_of_le (hδ1' n hnk B hB hm1) (by linarith)
  · have hnk' : k ≤ n := by omega
    have hs0 := rep_meas m x0
    set s0 := rep m x0
    have e1 : m ((s0 ∪ B) ∆ s0) < ENNReal.ofReal r := by
      refine lt_of_le_of_lt (measure_mono ?_) hmr
      intro x hx
      simp only [Set.mem_symmDiff, Set.mem_union] at hx
      tauto
    have e2 : m ((s0 \ B) ∆ s0) < ENNReal.ofReal r := by
      refine lt_of_le_of_lt (measure_mono ?_) hmr
      intro x hx
      simp only [Set.mem_symmDiff, Set.mem_diff] at hx
      tauto
    have a1 := hnear _ (hs0.union hB) e1 n hnk' k le_rfl
    have a2 := hnear _ (hs0.diff hB) e2 n hnk' k le_rfl
    have hsplit : ∀ j, l j (s0 ∪ B) = l j (s0 \ B) + l j B := by
      intro j
      have hd : Disjoint (s0 \ B) B := Set.disjoint_left.2 fun x hx hx' => hx.2 hx'
      rw [← VectorMeasure.of_union hd (hs0.diff hB) hB]
      congr 1; ext x; simp
    have hkB := hδ1' k (Nat.lt_succ_self k) B hB hm1
    have : l n B - l k B = (l n (s0 ∪ B) - l k (s0 ∪ B)) - (l n (s0 \ B) - l k (s0 \ B)) := by
      rw [hsplit n, hsplit k]; ring
    have h3 : ‖l n B - l k B‖ ≤ 2 * ε' := by
      rw [this]
      calc _ ≤ ‖l n (s0 ∪ B) - l k (s0 ∪ B)‖ + ‖l n (s0 \ B) - l k (s0 \ B)‖ := norm_sub_le _ _
        _ ≤ 2 * ε' := by linarith
    calc ‖l n B‖ = ‖(l n B - l k B) + l k B‖ := by rw [sub_add_cancel]
      _ ≤ ‖l n B - l k B‖ + ‖l k B‖ := norm_add_le _ _
      _ < ε := by linarith

end TuriMath.VitaliHahnSaks
