import Mathlib
import Theorems.VitaliHahnSaks.Equiv

/-! # Vitali–Hahn–Saks: basic facts on complex measures (Euler) -/

open MeasureTheory Filter Topology
open scoped ENNReal

universe u

namespace TuriMath.VitaliHahnSaks

variable {S : Type u} [MeasurableSpace S]

/-- Half of the `4K` bound: for a real-linear `φ` with `|φ z| ≤ ‖z‖`. -/
lemma sum_abs_le_two (ν : ComplexMeasure S) (K : ℝ) (h : ∀ F, MeasurableSet F → ‖ν F‖ ≤ K)
    (k : ℕ) (A : Fin k → Set S) (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (φ : ℂ →ₗ[ℝ] ℝ) (hφ : ∀ z, |φ z| ≤ ‖z‖) :
    ∑ i, |φ (ν (A i))| ≤ 2 * K := by
  classical
  set P : Finset (Fin k) := Finset.univ.filter fun i => 0 ≤ φ (ν (A i)) with hP
  have hPd : ∀ Q : Finset (Fin k), Set.PairwiseDisjoint (↑Q : Set (Fin k)) A :=
    fun Q i _ j _ hij => hd hij
  have hP1 : ∑ i ∈ P, φ (ν (A i)) ≤ K := by
    have := VectorMeasure.of_biUnion_finset (v := ν) (hPd P) (fun b _ => hA b)
    rw [← map_sum, ← this]
    exact (le_abs_self _).trans ((hφ _).trans (h _ (MeasurableSet.biUnion P.countable_toSet
      fun b _ => hA b)))
  have hP2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 ≤ φ (ν (A i))), -φ (ν (A i)) ≤ K := by
    have := VectorMeasure.of_biUnion_finset (v := ν)
      (hPd (Finset.univ.filter (fun i => ¬ 0 ≤ φ (ν (A i))))) (fun b _ => hA b)
    rw [Finset.sum_neg_distrib, ← map_sum, ← this]
    refine (neg_le_abs _).trans ((hφ _).trans (h _ ?_))
    exact MeasurableSet.biUnion (Finset.countable_toSet
      (Finset.univ.filter (fun i => ¬ 0 ≤ φ (ν (A i))))) fun b _ => hA b
  have : ∑ i, |φ (ν (A i))| = ∑ i ∈ P, φ (ν (A i)) +
      ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 ≤ φ (ν (A i))), -φ (ν (A i)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 ≤ φ (ν (A i)))]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => abs_of_nonneg (by simpa [hP] using hi)
    · exact Finset.sum_congr rfl fun i hi => abs_of_neg (by simpa using hi)
  rw [this]; linarith

/-- If `‖ν F‖ ≤ K` for every measurable `F`, then every finite disjoint measurable family has
`∑ ‖ν (A i)‖ ≤ 4 K`. (Split into real/imaginary parts and positive/negative indices.) -/
lemma sum_norm_le_four (ν : ComplexMeasure S) (K : ℝ) (h : ∀ F, MeasurableSet F → ‖ν F‖ ≤ K)
    (k : ℕ) (A : Fin k → Set S) (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) : ∑ i, ‖ν (A i)‖ ≤ 4 * K := by
  have h1 := sum_abs_le_two ν K h k A hA hd Complex.reLm Complex.abs_re_le_norm
  have h2 := sum_abs_le_two ν K h k A hA hd Complex.imLm Complex.abs_im_le_norm
  calc ∑ i, ‖ν (A i)‖ ≤ ∑ i, (|(ν (A i)).re| + |(ν (A i)).im|) :=
        Finset.sum_le_sum fun i _ => Complex.norm_le_abs_re_add_abs_im _
    _ = ∑ i, |Complex.reLm (ν (A i))| + ∑ i, |Complex.imLm (ν (A i))| := by
        rw [← Finset.sum_add_distrib]; rfl
    _ ≤ 4 * K := by linarith

/-- Uniform bound on `‖ν F‖` bounds the variation. -/
lemma variation_le_of_norm_le (ν : ComplexMeasure S) (K : ℝ)
    (h : ∀ F, MeasurableSet F → ‖ν F‖ ≤ K) : ν.variation Set.univ ≤ ENNReal.ofReal (4 * K) :=
  var_le_of_bound ν (4 * K) (fun k A hA hd => sum_norm_le_four ν K h k A hA hd)

/-- The variation of a complex measure is a finite measure (uses Mathlib's
`VectorMeasure.norm_apply_le_bound`). -/
lemma variation_univ_lt_top (ν : ComplexMeasure S) : ν.variation Set.univ < ⊤ :=
  (variation_le_of_norm_le ν (ν.bound : ℝ)
    (fun F _ => VectorMeasure.norm_apply_le_bound)).trans_lt ENNReal.ofReal_lt_top

instance (ν : ComplexMeasure S) : IsFiniteMeasure ν.variation :=
  ⟨variation_univ_lt_top ν⟩

/-- ε–δ absolute continuity: if `|ν| ≪ m` then small `m`-measure forces small `‖ν B‖`. -/
lemma eps_delta (ν : ComplexMeasure S) (m : Measure S) (h : ν.variation ≪ m)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : Set S, MeasurableSet B → m B < ENNReal.ofReal δ → ‖ν B‖ < ε := by
  by_contra H
  push Not at H
  choose B hBm hBlt hBge using fun j : ℕ => H ((1 / 2 : ℝ) ^ j) (by positivity)
  have hsum : ∑' j, m (B j) ≠ ⊤ := by
    have h1 : ∀ j, m (B j) ≤ 2⁻¹ ^ j := fun j => by
      have := (hBlt j).le
      rwa [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat] at this
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h1)
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    simp
  have hlim0 : m (limsup B atTop) = 0 := measure_limsup_atTop_eq_zero hsum
  set T : ℕ → Set S := fun N => ⋃ j, ⋃ (_ : N ≤ j), B j with hT
  have hTm : ∀ N, MeasurableSet (T N) := fun N =>
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hBm j
  have hTanti : Antitone T := fun a b hab => by
    intro x hx
    simp only [hT, Set.mem_iUnion] at hx ⊢
    obtain ⟨j, hj, hx⟩ := hx
    exact ⟨j, hab.trans hj, hx⟩
  have hinter : (⋂ N, T N) = limsup B atTop := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    simp [hT, Set.iSup_eq_iUnion, Set.iInf_eq_iInter]
  have hν : ENNReal.ofReal ε ≤ ν.variation (⋂ N, T N) := by
    refine ge_of_tendsto' (tendsto_measure_iInter_atTop (μ := ν.variation)
      (fun N => (hTm N).nullMeasurableSet) hTanti ⟨0, measure_ne_top _ _⟩) fun N => ?_
    calc ENNReal.ofReal ε ≤ ‖ν (B N)‖ₑ := by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hBge N)
      _ ≤ ν.variation (B N) := VectorMeasure.eNorm_measure_le_variation ν _
      _ ≤ ν.variation (T N) := measure_mono fun x hx => by
          simp only [hT, Set.mem_iUnion]; exact ⟨N, le_rfl, hx⟩
  rw [hinter, h hlim0] at hν
  simp at hν
  exact absurd hν (not_le.mpr hε)

/-- A finite measure dominating all the variations `|l n|`. -/
lemma exists_dominating (l : ℕ → ComplexMeasure S) :
    ∃ m : Measure S, IsFiniteMeasure m ∧ ∀ n, (l n).variation ≪ m := by
  set V : ℕ → ℝ≥0∞ := fun n => (l n).variation Set.univ with hV
  have hVt : ∀ n, V n < ⊤ := fun n => variation_univ_lt_top (l n)
  set c : ℕ → ℝ≥0∞ := fun n => ((2 : ℝ≥0∞) ^ (n + 1) * (V n + 1))⁻¹ with hc
  have hb1 : ∀ n, (V n + 1) ≠ 0 := fun n => by simp
  have hb2 : ∀ n, (V n + 1) ≠ ⊤ := fun n => (ENNReal.add_lt_top.2 ⟨hVt n, by simp⟩).ne
  have ha1 : ∀ n, ((2 : ℝ≥0∞) ^ (n + 1)) ≠ 0 := fun n => by simp
  have ha2 : ∀ n, ((2 : ℝ≥0∞) ^ (n + 1)) ≠ ⊤ := fun n => by simp
  have hcne : ∀ n, c n ≠ 0 := fun n => by
    simp only [hc, ne_eq, ENNReal.inv_eq_zero]
    exact ENNReal.mul_ne_top (ha2 n) (hb2 n)
  refine ⟨Measure.sum fun n => c n • (l n).variation, ?_, fun n s hs => ?_⟩
  · constructor
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have h1 : ∀ n, (c n • (l n).variation) Set.univ ≤ 2⁻¹ * 2⁻¹ ^ n := by
      intro n
      simp only [Measure.smul_apply, smul_eq_mul, hc]
      change (2 ^ (n + 1) * (V n + 1))⁻¹ * V n ≤ _
      calc (2 ^ (n + 1) * (V n + 1))⁻¹ * V n
          ≤ (2 ^ (n + 1) * (V n + 1))⁻¹ * (V n + 1) :=
            mul_le_mul_right (le_self_add) _
        _ = (2 ^ (n + 1))⁻¹ := by
            rw [ENNReal.mul_inv (Or.inr (hb2 n)) (Or.inr (hb1 n)), mul_assoc,
              ENNReal.inv_mul_cancel (hb1 n) (hb2 n), mul_one]
        _ = 2⁻¹ * 2⁻¹ ^ n := by rw [ENNReal.inv_pow, pow_succ, mul_comm]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum h1) ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.mul_lt_top (by simp) (by simp)
  · have h := Measure.le_sum (fun n => c n • (l n).variation) n s
    rw [hs] at h
    simp only [Measure.smul_apply, smul_eq_mul, nonpos_iff_eq_zero, mul_eq_zero] at h
    exact h.resolve_left (hcne n)

end TuriMath.VitaliHahnSaks
