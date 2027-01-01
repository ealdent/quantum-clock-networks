import RadiationDensity
import RadiationOrbit
import RadiationNarrow

/-!
Concrete normalized vectors for both constructions in Orbit.Space. This
connects the exact samples and flat-band bounds to the unitary group.
-/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Radiation.Example

open Orbit Spectral

variable {n : ℕ}

def band (j : Fin n) := Ioc (energy j 0) (energy j 1)

lemma positive_band (j : Fin n) : band j ⊆ Ioi (0:ℝ) := by
  exact fun _ hk => (bounded_energy j (left_mem_Icc.mpr zero_le_one)).1.trans hk.1

lemma one_band {i j : Fin n} {k : ℝ} (hi : k ∈ band i) (hj : k ∈ band j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have hlt := disjoint_bands i j h (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one)
    exact False.elim ((hj.2.trans_lt hlt).not_ge hi.1.le)
  · exact h
  · have hlt := disjoint_bands j i h (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one)
    exact False.elim ((hi.2.trans_lt hlt).not_ge hj.1.le)

def coeff (j : Fin n) (k : ℝ) : ℂ := (Real.sqrt (density j k) : ℂ)

def profile (n : ℕ) (k : ℝ) : ℂ := ∑ j : Fin n, (band j).indicator (coeff j) k

lemma coeff_continuous (j : Fin n) : Continuous (coeff j) :=
  Complex.continuous_ofReal.comp (density_continuous j).sqrt

lemma profile_mem (n : ℕ) : MemLp (profile n) 2 dk := by
  refine memLp_finset_sum Finset.univ (f := fun j : Fin n => (band j).indicator (coeff j)) ?_
  intro j _
  apply (memLp_indicator_iff_restrict (show MeasurableSet (band j) from measurableSet_Ioc)).mpr
  exact (memLp_two_iff_integrable_sq_norm (coeff_continuous j).aestronglyMeasurable).mpr
    ((coeff_continuous j).norm.pow 2).integrableOn_Ioc

def packet (n : ℕ) : Space := (profile_mem n).toLp _

theorem compact_support (n : ℕ) :
    ∀ᵐ k ∂dk, packet n k ≠ 0 → 0 < k ∧ k ≤ 2 * Real.log 4 := by
  filter_upwards [(profile_mem n).coeFn_toLp] with k hk
  change packet n k = profile n k at hk
  intro hn
  rw [hk] at hn
  by_cases h : ∃ i : Fin n, k ∈ band i
  · obtain ⟨i, hi⟩ := h
    exact ⟨positive_band i hi, hi.2.trans
      (bounded_energy i (right_mem_Icc.mpr zero_le_one)).2⟩
  exact False.elim (hn (Finset.sum_eq_zero fun i _ =>
    indicator_of_notMem (fun hx => h ⟨i,hx⟩) _))

lemma profile_product (n : ℕ) (u v : ℝ → ℝ) (k : ℝ) :
    ⟪phase (u k) * profile n k, phase (v k) * profile n k⟫_ℂ =
      ∑ j : Fin n, (band j).indicator (fun r => conj (vector u j r) * vector v j r) k := by
  by_cases h : ∃ i : Fin n, k ∈ band i
  · obtain ⟨i, hi⟩ := h
    have he (j : Fin n) (hj : j ≠ i) : k ∉ band j := fun hj' => hj (one_band hj' hi)
    have hu : profile n k = coeff i k := by
      rw [profile, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), indicator_of_mem hi]
      exact fun j _ hj => indicator_of_notMem (he j hj) _
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), indicator_of_mem hi, hu]
    · rw [RCLike.inner_apply]
      unfold coeff vector
      simp only [map_mul, Complex.conj_ofReal]
      ring
    exact fun j _ hj => indicator_of_notMem (he j hj) _
  · have hz (i : Fin n) : k ∉ band i := fun hi => h ⟨i,hi⟩
    simp [profile, hz]

theorem packet_inner (n : ℕ) (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (t s : ℝ) :
    ⟪U hf.measurable t (packet n), U hg.measurable s (packet n)⟫_ℂ =
      dkPair n (fun k => t * f k) (fun k => s * g k) := by
  let u := fun k => t * f k
  let v := fun k => s * g k
  let F := fun (j : Fin n) r => conj (vector u j r) * vector v j r
  have hc (j : Fin n) : Continuous (F j) := by
    have hρ := density_continuous j
    unfold F vector u v phase
    fun_prop
  have hI (j : Fin n) : Integrable ((band j).indicator (F j)) dk :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (hc j).integrableOn_Ioc
  rw [L2.inner_def]
  calc
    _ = ∫ k, ∑ j : Fin n, (band j).indicator (F j) k ∂dk := by
      apply integral_congr_ae
      filter_upwards [U_ae hf.measurable t (packet n), U_ae hg.measurable s (packet n),
        (profile_mem n).coeFn_toLp] with k hk hl hp
      change packet n k = profile n k at hp
      rw [hk, hl, hp]
      exact profile_product n u v k
    _ = _ := by
      rw [integral_finset_sum _ (fun j _ => hI j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_indicator (show MeasurableSet (band j) from measurableSet_Ioc),
        dk, Measure.restrict_restrict_of_subset (positive_band j),
        intervalIntegral.integral_of_le (band_width_pos j).le]
      rfl

lemma H_cont : Continuous H := by unfold H; fun_prop

theorem clock_samples (hn : 0 < n) (m l : ℤ) :
    ⟪P (tick n m) (packet n), P (tick n l) (packet n)⟫_ℂ =
      if l = m then 1 else 0 :=
  (packet_inner n H H H_cont H_cont _ _).trans (dk_ticks hn m l)

theorem packet_unit (hn : 0 < n) : ‖packet n‖ = 1 := by
  have h := clock_samples hn 0 0
  rw [LinearIsometryEquiv.inner_map_map, if_pos rfl] at h
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h]
  simp

theorem clock_rejects_free (hn : 0 < n) {m : ℤ} (hm : m ≠ 0) (s : ℝ) :
    ‖⟪P (tick n m) (packet n), A s (packet n)⟫_ℂ‖^2 ≤ 1 / (n:ℝ) := by
  have he := packet_inner n H id H_cont continuous_id (tick n m) s
  change ⟪P (tick n m) (packet n), A s (packet n)⟫_ℂ = _ at he
  rw [he]
  exact dk_fidelity hn hm s

def flatFn (a b : ℝ) : ℝ → ℂ :=
  (Ioc a b).indicator fun _ => (Real.sqrt ((b-a)⁻¹) : ℂ)

lemma flat_mem (a b : ℝ) : MemLp (flatFn a b) 2 dk :=
  (memLp_indicator_const 2 measurableSet_Ioc _ (Or.inr measure_Ioc_lt_top.ne))

def flat (a b : ℝ) : Space := (flat_mem a b).toLp _

theorem flat_inner {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (t s : ℝ) :
    ⟪A s (flat a b), P t (flat a b)⟫_ℂ =
      (∫ k in a..b, Flat.wave t s k) / ((b-a : ℝ) : ℂ) := by
  have hs : Ioc a b ⊆ Ioi (0:ℝ) := fun _ h => ha.trans_lt h.1
  have hsq : (Real.sqrt ((b-a)⁻¹) : ℂ)^2 = ((b-a : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (inv_nonneg.mpr (sub_nonneg.mpr hab.le)),
      Complex.ofReal_inv]
  rw [L2.inner_def]
  calc
    _ = ∫ k, (Ioc a b).indicator (fun r => Flat.wave t s r / ((b-a : ℝ) : ℂ)) k ∂dk := by
      apply integral_congr_ae
      filter_upwards [U_ae (measurable_id : Measurable (id : ℝ → ℝ)) s (flat a b),
        U_ae H_measurable t (flat a b), (flat_mem a b).coeFn_toLp] with k hk hl hp
      change flat a b k = flatFn a b k at hp
      by_cases h : k ∈ Ioc a b
      · simp only [P, A, hk, hl, hp, flatFn, indicator_of_mem h, id_eq, RCLike.inner_apply,
          map_mul, phase_conj, Complex.conj_ofReal, Flat.wave, sub_eq_add_neg, phase_add]
        rw [sub_eq_add_neg] at hsq
        rw [div_eq_mul_inv, ← hsq]
        ring
      simp [P, A, hk, hl, hp, flatFn, h]
    _ = _ := by
      rw [integral_indicator measurableSet_Ioc, dk, Measure.restrict_restrict_of_subset hs,
        ← intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_div]

theorem flat_unit {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : ‖flat a b‖ = 1 := by
  have h := flat_inner ha hab 0 0
  have hc : ((b - a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hab).ne'
  simp only [P, A, U_zero, Flat.wave, zero_mul, sub_zero, phase_zero,
    intervalIntegral.integral_const, Complex.real_smul, mul_one, div_self hc] at h
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h]
  simp

theorem flat_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {t : ℝ} (ht : t ≠ 0) :
    (1 - ‖⟪A (t * rate ((a+b)/2)) (flat a b), P t (flat a b)⟫_ℂ‖^2 ≤
      (|t| * rate a * (b-a)^2)^2 / 1280) ∧
    (∀ s : ℝ, ‖⟪A s (flat a b), P t (flat a b)⟫_ℂ‖^2 ≤
        64 / (|t| * rate b * (b-a)^2)) := by
  simp_rw [flat_inner ha hab]
  exact ⟨Flat.narrow_converse hab t, Flat.fidelity_bound hab ht⟩

end Radiation.Example

#print axioms Radiation.Example.compact_support
#print axioms Radiation.Example.packet_inner
#print axioms Radiation.Example.packet_unit
#print axioms Radiation.Example.clock_samples
#print axioms Radiation.Example.clock_rejects_free
#print axioms Radiation.Example.flat_unit
#print axioms Radiation.Example.flat_bounds
