import GowdyVolumeCompressPacket
import GowdyVolumeCompressModulate

/-! # A common pair of test packets for all half-line events

The incoming packet is supported on positive frequencies, the comparison
packet on negative frequencies. Both are modulated by the threshold.
Their exact off-diagonal matrix element has modulus 1/π for a unit fibre. -/

noncomputable section
namespace ADM.Gowdy.VolumeCompress
open History MeasureTheory Set Filter ArealEnergy ArealFourier ArealWindow ArealHardy
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

section Pair

omit [CompleteSpace E]

def incoming (c : ℝ) (v : E) : Kin E :=
  ArealFree.W 0 c (tensor pulse v)

def comparison (c : ℝ) (v : E) : Kin E :=
  ArealFree.W 0 c (tensor mirror v)

theorem incoming_norm (c : ℝ) (v : E) : ‖incoming c v‖ = ‖v‖ := by
  rw [incoming,LinearIsometryEquiv.norm_map,tensor_norm,pulse_norm,one_mul]

theorem comparison_norm (c : ℝ) (v : E) : ‖comparison c v‖ = ‖v‖ := by
  rw [comparison,LinearIsometryEquiv.norm_map,tensor_norm,mirror_norm,one_mul]

theorem incoming_pos (c : ℝ) (v : E) : pos (incoming c v) = incoming c v := by
  rw [incoming,pos_modulate]
  congr 1
  apply pos_eq
  filter_upwards [tensor_ae pulse v,pulse_ae] with k ht hk
  intro hn
  rw [ht,hk,wave,indicator_of_notMem (mt mem_Ioi.mp (not_lt.mpr hn)),zero_smul]

theorem comparison_pos (c : ℝ) (v : E) : pos (comparison c v) = 0 := by
  rw [comparison,pos_modulate]
  suffices h : pos (tensor mirror v) = 0 by rw [h,map_zero]
  apply Lp.ext
  filter_upwards [event_ae (measurableSet_Ioi (a := (0:ℝ))) (tensor mirror v),
    tensor_ae mirror v,mirror_ae,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp pulse_ae,
    Lp.coeFn_zero E 2 (volume : Measure ℝ)] with k he ht hm hw hz
  change pulse (-k) = wave (-k) at hw
  rw [pos,he,hz,Pi.zero_apply]
  by_cases h : k ∈ Ioi (0 : ℝ)
  · have hn : -k ∉ Ioi (0 : ℝ) := not_lt.mpr (neg_nonpos.mpr (mem_Ioi.mp h).le)
    rw [indicator_of_mem h,ht,hm,hw,wave,indicator_of_notMem hn,zero_smul]
  rw [indicator_of_notMem h]

end Pair

theorem coefficient_zero (v w : E) :
    ⟪tensor mirror v,Q 0 (tensor pulse w)⟫_ℂ =
      (-Complex.I / (Real.pi : ℂ)) * ⟪v,w⟫_ℂ := by
  rw [Q_coefficient,fourier_tensor,fourier_tensor,← response_integral,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [(tensor_ae (Weyl.fourier mirror) v).filter_mono ae_restrict_le,
    (tensor_ae (Weyl.fourier pulse) w).filter_mono ae_restrict_le,
    fourier_mirror.filter_mono ae_restrict_le,fourier_pulse.filter_mono ae_restrict_le]
      with q hc ht hm hp
  rw [hc,ht,hm,hp,inner_smul_left,inner_smul_right,response_conj,sq,mul_assoc]

theorem coefficient (c : ℝ) (v w : E) :
    ⟪comparison c v,Q c (incoming c w)⟫_ℂ =
      (-Complex.I / (Real.pi : ℂ)) * ⟪v,w⟫_ℂ := by
  have h := Q_modulate 0 c (tensor pulse w)
  rw [zero_add] at h
  rw [comparison,incoming,h,LinearIsometryEquiv.inner_map_map,coefficient_zero]

theorem leakage (c : ℝ) {v : E} (hv : ‖v‖ = 1) :
    1 / Real.pi ≤ ‖neg (Q c (incoming c v))‖ := by
  have he : ⟪comparison c v,neg (Q c (incoming c v))⟫_ℂ = -Complex.I / (Real.pi : ℂ) := by
    have h := congrArg (fun x => ⟪comparison c v,x⟫_ℂ) (pos_add_neg (Q c (incoming c v)))
    dsimp only at h
    rw [inner_add_right,← pos_inner,comparison_pos,inner_zero_left,zero_add,coefficient,
      inner_self_eq_norm_sq_to_K,hv,RCLike.ofReal_one,one_pow,mul_one] at h
    exact h
  have h := norm_inner_le_norm (𝕜 := ℂ) (comparison c v) (neg (Q c (incoming c v)))
  rw [he,norm_div,norm_neg,Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,
    comparison_norm,hv,one_mul] at h
  exact h

#print axioms incoming
#print axioms comparison
#print axioms incoming_norm
#print axioms comparison_norm
#print axioms incoming_pos
#print axioms comparison_pos
#print axioms coefficient_zero
#print axioms coefficient
#print axioms leakage

end ADM.Gowdy.VolumeCompress
