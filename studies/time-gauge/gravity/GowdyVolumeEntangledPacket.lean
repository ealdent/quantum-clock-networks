import GowdyVolumeChannelProduct

/-! # A fixed unit packet resolving two distinct displacements

Its Fourier transform is a normalized box of width half the gap,
so the two translates have disjoint supports. -/

noncomputable section
namespace ADM.Gowdy.VolumeEntangled
open Filter Set MeasureTheory History VolumeProp VolumeChannel
open ArealFourier (tensor tensor_norm tensor_inner fourier)
open VolumeRotor (separation separation_le le_separation Product tensor_product)
open Weyl (phase W)
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

def box (r : ℝ) : Weyl.H :=
  indicatorConstLp 2 (measurableSet_Icc (a := (0 : ℝ)) (b := r))
    (by rw [Real.volume_Icc]; finiteness) (1:ℂ)

theorem box_pos {r : ℝ} (hr : 0 < r) : 0 < ‖box r‖ := by
  rw [box, norm_indicatorConstLp (by norm_num) (by norm_num), measureReal_def,
    Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hr.le, norm_one, one_mul]
  exact Real.rpow_pos_of_pos hr _

theorem box_support (r : ℝ) : ∀ᵐ x : ℝ, x ∉ Icc 0 r → box r x = 0 := by
  unfold box
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc (a := (0 : ℝ)) (b := r))
    (hμs := show volume (Icc 0 r) ≠ ⊤ by rw [Real.volume_Icc]; finiteness)
    (c := (1 : ℂ))] with x hx h
  rw [hx, indicator_of_notMem h]

theorem box_orthogonal {r d e : ℝ} (hr : r < |d-e|) :
    ⟪W d 0 (box r), W e 0 (box r)⟫_ℂ = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Weyl.W_ae d 0 (box r), Weyl.W_ae e 0 (box r),
    (measurePreserving_sub_right volume d).quasiMeasurePreserving.ae (box_support r),
    (measurePreserving_sub_right volume e).quasiMeasurePreserving.ae (box_support r)]
    with x hd he hs ht
  rw [hd, he, Weyl.action, Weyl.action, Pi.zero_apply]
  by_cases h : x-d ∈ Icc 0 r
  · have h' : x-e ∉ Icc 0 r := by
      intro hx
      exact hr.not_ge (abs_le.mpr ⟨by linarith only [h.2, hx.1], by linarith only [h.1, hx.2]⟩)
    rw [ht h', mul_zero, inner_zero_right]
  rw [hs h, mul_zero, inner_zero_left]

def packet (d e : ℝ) : Weyl.H :=
  let g := box (|d-e|/2)
  Weyl.fourier.symm ((‖g‖:ℂ)⁻¹ • g)

theorem packet_unit {d e : ℝ} (hne : d ≠ e) : ‖packet d e‖ = 1 := by
  have hn := box_pos (half_pos (abs_pos.mpr (sub_ne_zero.mpr hne)))
  unfold packet
  dsimp only
  rw [LinearIsometryEquiv.norm_map, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hn.le, inv_mul_cancel₀ hn.ne']

theorem packet_orthogonal {d e : ℝ} (hne : d ≠ e) :
    ⟪W 0 d (packet d e), W 0 e (packet d e)⟫_ℂ = 0 := by
  rw [← Weyl.fourier.inner_map_map, Weyl.fourier_W, Weyl.fourier_W, neg_zero]
  unfold packet
  dsimp only
  rw [LinearIsometryEquiv.apply_symm_apply, map_smul, map_smul, inner_smul_left,
    inner_smul_right, box_orthogonal (half_lt_self (abs_pos.mpr (sub_ne_zero.mpr hne))),
    mul_zero, mul_zero]

theorem common_offset (f : Weyl.H) (d e r : ℝ) :
    ⟪W 0 (d+r) f, W 0 (e+r) f⟫_ℂ = ⟪W 0 d f, W 0 e f⟫_ℂ := by
  rw [Weyl.W_gram, Weyl.W_gram, add_sub_add_right_eq_sub]
  simp

#print axioms box
#print axioms box_pos
#print axioms box_support
#print axioms box_orthogonal
#print axioms packet
#print axioms packet_unit
#print axioms packet_orthogonal
#print axioms common_offset

end ADM.Gowdy.VolumeEntangled
