import TorusTomographyStability

/-! # One global decoder and a deterministic error bound for all sufficiently fine cutoffs -/
noncomputable section
namespace ADM.Quantum.TorusTomography
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
open TorusUnitary (Path)
open TorusRead (read)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1100000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
attribute [local instance] TorusUnitary.Path.realE

variable {D : Submodule ℂ E}

/-- The finite table of probabilities, with the sup norm on its readings. -/
def table (A : Path E) (κ s : ℝ) (P : Finset (Probe D)) (t : ℝ) : ↥P → ℝ :=
  fun w => read A κ s w.val.p w.val.x t

theorem table_continuous (A : Path E) (κ s : ℝ) (P : Finset (Probe D)) :
    Continuous (table A κ s P) :=
  continuous_pi fun w => TorusRead.read_continuous A κ s w.val.p w.val.x

variable {A : Path E} {κ s l h δ : ℝ} {P : Finset (Probe D)}

theorem Resolves.table_lower (hP : Resolves A κ s (Icc l h) P δ)
    {r t : ℝ} (hr : r ∈ Icc l h) (ht : t ∈ Icc l h) :
    δ * |r-t| ≤ ‖table A κ s P r - table A κ s P t‖ := by
  obtain ⟨w,hw,he⟩ := hP r hr t ht
  have hu := norm_le_pi_norm (table A κ s P r - table A κ s P t) ⟨w,hw⟩
  rw [Real.norm_eq_abs] at hu
  exact he.trans hu

private def cost (A : Path E) (κ s : ℝ) (P : Finset (Probe D)) (δ : ℝ) (v : ↥P → ℝ)
    (r : ℝ) := r + ‖v - table A κ s P r‖ / δ

/-- Lipschitz extension of the inverse from the exact curve to arbitrary data. -/
def decode (A : Path E) (κ s l h : ℝ) (P : Finset (Probe D)) (δ : ℝ) (v : ↥P → ℝ) :=
  sInf (cost A κ s P δ v '' Icc l h)

private theorem bounded_cost (A : Path E) (κ s l h : ℝ) (P : Finset (Probe D))
    (hd : 0 < δ) (v : ↥P → ℝ) :
    BddBelow (cost A κ s P δ v '' Icc l h) := by
  refine ⟨l,?_⟩
  rintro _ ⟨r,hr,rfl⟩
  exact hr.1.trans (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hd.le))

theorem Resolves.decode_exact (hP : Resolves A κ s (Icc l h) P δ)
    (hd : 0 < δ) {t : ℝ} (ht : t ∈ Icc l h) :
    decode A κ s l h P δ (table A κ s P t) = t := by
  apply le_antisymm
  · have he := csInf_le (bounded_cost A κ s l h P hd (table A κ s P t))
      (mem_image_of_mem _ ht)
    simpa only [cost,sub_self,norm_zero,zero_div,add_zero,decode] using he
  · refine le_csInf ⟨_,mem_image_of_mem _ ht⟩ ?_
    rintro _ ⟨r,hr,rfl⟩
    have hc := hP.table_lower ht hr
    rw [mul_comm] at hc
    have hh := (le_abs_self (t-r)).trans ((le_div_iff₀ hd).mpr hc)
    unfold cost
    linarith

omit [CompleteSpace E] in
private theorem triangle (u v w : ↥P → ℝ) : ‖u-w‖ ≤ ‖u-v‖ + ‖v-w‖ := by
  simpa only [dist_eq_norm] using dist_triangle u v w

private theorem decode_sub (A : Path E) (κ : ℝ) (hs : s ∈ Icc l h) (hd : 0 < δ)
    (v w : ↥P → ℝ) :
    decode A κ s l h P δ v - decode A κ s l h P δ w ≤ ‖v-w‖ / δ := by
  rw [sub_le_comm]
  refine le_csInf ⟨_,mem_image_of_mem _ hs⟩ ?_
  rintro _ ⟨r,hr,rfl⟩
  have hv : decode A κ s l h P δ v ≤ cost A κ s P δ v r :=
    csInf_le (bounded_cost A κ s l h P hd v) (mem_image_of_mem _ hr)
  have hn := div_le_div_of_nonneg_right (triangle v w (table A κ s P r)) hd.le
  rw [add_div] at hn
  unfold cost at hv ⊢
  linarith

theorem decode_bound (A : Path E) (κ : ℝ) (hs : s ∈ Icc l h) (hd : 0 < δ)
    (v w : ↥P → ℝ) :
    |decode A κ s l h P δ v - decode A κ s l h P δ w| ≤ ‖v-w‖ / δ := by
  refine abs_sub_le_iff.mpr ⟨decode_sub A κ hs hd v w,?_⟩
  rw [norm_sub_rev]
  exact decode_sub A κ hs hd w v

theorem Resolves.decode_error (hP : Resolves A κ s (Icc l h) P δ) (hs : s ∈ Icc l h)
    (hd : 0 < δ) {t : ℝ} (ht : t ∈ Icc l h) (v : ↥P → ℝ) :
    |decode A κ s l h P δ v - t| ≤ ‖v - table A κ s P t‖ / δ := by
  simpa only [hP.decode_exact hd ht] using decode_bound A κ hs hd v (table A κ s P t)

/-- Use the ideal decoder unchanged for a perturbed Hamiltonian and noisy data. -/
theorem Resolves.decode_perturbed (hP : Resolves A κ s (Icc l h) P δ) (hs : s ∈ Icc l h)
    (hd : 0 < δ) {t : ℝ} (ht : t ∈ Icc l h) (v : ↥P → ℝ)
    (B : Path E) {ε : ℝ} (he : ∀ r ∈ Icc l h, ‖B.H r - A.H r‖ ≤ ε) :
    |decode A κ s l h P δ v - t| ≤
      (‖v - table B κ s P t‖ + 2 * (|κ| * ε * |t-s|)) / δ := by
  have he0 := (norm_nonneg _).trans (he s hs)
  have hc : ‖table B κ s P t - table A κ s P t‖ ≤ 2 * (|κ| * ε * |t-s|) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro w
    rw [Real.norm_eq_abs]
    exact TorusRead.bias B A κ s t w.val.p_unit w.val.x_unit
      (fun r hr => he r (uIcc_subset_Icc hs ht hr))
  refine (hP.decode_error hs hd ht v).trans (div_le_div_of_nonneg_right ?_ hd.le)
  exact (triangle v _ _).trans (add_le_add le_rfl hc)

#print axioms Resolves.table_lower
#print axioms Resolves.decode_exact
#print axioms decode_bound
#print axioms Resolves.decode_error
#print axioms Resolves.decode_perturbed

end ADM.Quantum.TorusTomography
