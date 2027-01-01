import GowdyProduct

/-! # Complex vacuum overlap control for the actual finite tensor products

Summability controls both the phase and the modulus. No choice of one-site
phases is made, including at sites with zero vacuum overlap.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUVProduct
open Filter Product
open scoped InnerProductSpace ComplexConjugate Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Absolute summability of the full complex departure from unit overlap. -/
abbrev Admissible (h : Vacuum H) (U : ℕ → Op H) : Prop :=
  Summable (fun i => ‖⟪h.val,U i h.val⟫_ℂ - 1‖)

theorem Admissible.inverse {h : Vacuum H} {U : ℕ → Op H} (hu : Admissible h U) :
    Admissible h (Product.inverse U) := by
  refine Summable.congr hu fun i => ?_
  change ‖⟪h.val,U i h.val⟫_ℂ - 1‖ = ‖⟪h.val,(U i).symm h.val⟫_ℂ - 1‖
  rw [← (U i).inner_map_eq_flip, ← inner_conj_symm (U i h.val) h.val,
    ← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj, map_one]

theorem of_restricted {h : Vacuum H} {U : ℕ → Op H} (hu : Restricted h U) :
    Admissible h U := by
  refine hu.summable.congr fun i => ?_
  change deficit h U i = ‖⟪h.val,U i h.val⟫_ℂ - 1‖
  rw [norm_sub_rev, hu.real, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact (abs_of_nonneg (deficit_nonneg h U i)).symm

private theorem prod_bound (z : ℕ → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (s : Finset ℕ) :
    ‖(∏ i ∈ s, z i) - 1‖ ≤ ∑ i ∈ s, ‖z i - 1‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      show z i * (∏ j ∈ s, z j) - 1 = z i - 1 + z i * ((∏ j ∈ s, z j) - 1) by ring]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hz i)).trans ih

theorem dist_bound (h : Vacuum H) (U : ℕ → Op H) (f : Word h) {m n : ℕ}
    (hf : ∀ i ≥ m, f.val i = h.val) (hmn : m ≤ n) :
    dist (cutoff h U m (ket f)) (cutoff h U n (ket f)) ^ 2 ≤
      2 * ‖ket f‖ ^ 2 * ∑ i ∈ Finset.Ico m n, ‖⟪h.val,U i h.val⟫_ℂ - 1‖ := by
  let z := fun i => ⟪h.val,U i h.val⟫_ℂ
  have hz (i : ℕ) : ‖z i‖ ≤ 1 :=
    (norm_inner_le_norm h.val (U i h.val)).trans (by rw [(U i).norm_map,h.property,one_mul])
  have hi : ⟪ket f,ket f⟫_ℂ = ((‖ket f‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K _
  let Z := ∏ i ∈ Finset.Ico m n, z i
  have hZ : 1 - Z.re ≤ ∑ i ∈ Finset.Ico m n, ‖z i - 1‖ := by
    have hb := Complex.re_le_norm (1 - Z)
    rw [Complex.sub_re, Complex.one_re, norm_sub_rev] at hb
    exact hb.trans (prod_bound z hz _)
  rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), cutoff_inner h U f hf hmn, hi,
    (cutoff h U m).norm_map, (cutoff h U n).norm_map]
  change ‖ket f‖ ^ 2 - 2 * (((‖ket f‖ ^ 2 : ℝ) : ℂ) * Z).re + ‖ket f‖ ^ 2 ≤ _
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  convert mul_le_mul_of_nonneg_left hZ (show 0 ≤ 2 * ‖ket f‖ ^ 2 by positivity) using 1
  ring

/-- A single threshold works for every family with this summable majorant. -/
theorem finite_tail (h : Vacuum H) {d : ℕ → ℝ} (hd : Summable d)
    (f : Word h) {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ m, ∀ U : ℕ → Op H,
      (∀ i, ‖⟪h.val,U i h.val⟫_ℂ - 1‖ ≤ d i) →
      dist (cutoff h U m (ket f)) (cutoff h U n (ket f)) < ε := by
  let a := fun i => 2 * ‖ket f‖ ^ 2 * d i
  have hs : Summable a := hd.mul_left _
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hs.hasSum.tendsto_sum_nat.cauchySeq
    (ε ^ 2) (by positivity)
  refine ⟨max N (level f), fun m hm n hn U hb => ?_⟩
  obtain ⟨hM,hL⟩ := max_le_iff.mp hm
  have hf (i : ℕ) (hi : m ≤ i) := after_level f i (hL.trans hi)
  have hh := hN n (hM.trans hn) m hM
  rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ hn] at hh
  have hl : ∑ i ∈ Finset.Ico m n, a i < ε ^ 2 := (le_abs_self _).trans_lt hh
  simp only [a, ← Finset.mul_sum] at hl
  apply (sq_lt_sq₀ dist_nonneg he.le).mp
  exact (dist_bound h U f hf hn).trans_lt ((mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => hb i) (by positivity)).trans_lt hl)

theorem ket_cauchy (h : Vacuum H) (U : ℕ → Op H) (hu : Admissible h U) (f : Word h) :
    CauchySeq (fun n => cutoff h U n (ket f)) := by
  apply Metric.cauchySeq_iff'.mpr
  intro ε he
  obtain ⟨M,hM⟩ := finite_tail h hu f he
  exact ⟨M,fun n hn => by rw [dist_comm]; exact hM M le_rfl n hn U (fun _ => le_rfl)⟩

#print axioms Admissible
#print axioms Admissible.inverse
#print axioms of_restricted
#print axioms dist_bound
#print axioms finite_tail
#print axioms ket_cauchy

end ADM.Gowdy.VolumeUVProduct
