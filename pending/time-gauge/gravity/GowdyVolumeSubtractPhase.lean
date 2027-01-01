import GowdyVolumeSubtractBase

/-! # Exact change of evolution at all signed scales

The removed scalar appears as the phase exp(i ∫ λ / k). The same
formula holds before and after the linear drift is restored. -/
noncomputable section
namespace ADM.Gowdy.VolumeSubtract
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeProp VolumeFlow
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Weyl (phase)
variable {A : Model E} (d : Cut A)

theorem phase_deriv {f : ℝ → ℝ} {t v : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s => phase (f s)) (phase (f t) * ((v:ℂ) * Complex.I)) t :=
  (h.ofReal_comp.mul_const Complex.I).cexp

omit [CompleteSpace E] in
private theorem chain (B : E →L[ℂ] E) (z q : ℂ) (x : E) :
    (z * (q * Complex.I)) • x + z • ((-Complex.I) • B x) =
      (-Complex.I) • (B (z • x) - q • (z • x)) := by
  rw [map_smul,smul_sub,smul_smul,smul_smul,smul_smul,smul_smul,
    show z * (q * Complex.I) = -(-Complex.I * (q*z)) by ring,
    neg_smul,mul_comm z (-Complex.I),sub_eq_add_neg,add_comm,mul_assoc (-Complex.I)]

theorem Cut.fibre (k a b : ℝ) (x : E) :
    U d.model k a b x = phase (d.action a b / k) • U A k a b x := by
  let f t := phase (d.action a t / k) • U A k a t x
  have hs : (path d.model k⁻¹).Solves 1 univ f := by
    intro t _
    have hd := (phase_deriv ((d.action_deriv a t).div_const k)).smul
      (VolumeProp.derivative A k a t x)
    refine hd.congr_deriv ?_
    rw [Path.generator_apply,Complex.ofReal_one,mul_one]
    change _ = (-Complex.I) • ham d.model k t (f t)
    rw [d.ham_apply,add_comm]
    exact chain (ham A k t) _ _ _
  have hi : f a = x := by
    unfold f
    rw [d.action_self,zero_div,Weyl.phase_zero,one_smul,VolumeProp.self]
  exact ((congrArg (U d.model k a b) hi.symm).trans
    ((path d.model k⁻¹).U_unique 1 a b hs))

theorem Cut.dynamics_ae (a b : ℝ) (x : Kin E) :
    ⇑((dynamics d.model).U a b x) =ᵐ[volume]
      fun k => phase (d.action a b / k) • (dynamics A).U a b x k := by
  filter_upwards [VolumeProp.dynamics_ae d.model a b x,VolumeProp.dynamics_ae A a b x]
    with k h h'
  rw [h,h',d.fibre]

theorem Cut.history_ae (a b : ℝ) (x : Kin E) :
    ⇑((history d.model).U a b x) =ᵐ[volume]
      fun k => phase (d.action a b / k) • (history A).U a b x k := by
  change ⇑(total d.model a b x) =ᵐ[volume]
    fun k => phase (d.action a b / k) • total A a b x k
  filter_upwards [total_ae d.model a b x,total_ae A a b x] with k h h'
  rw [h,h',d.fibre,smul_comm]

theorem Cut.signed_scale_ae (a b : ℝ) (x : Kin E) :
    ∀ᵐ k : ℝ ∂volume, ‖(history d.model).U a b x k‖ = ‖(history A).U a b x k‖ := by
  filter_upwards [d.history_ae a b x] with k h
  rw [h,norm_smul,Weyl.phase_norm,one_mul]

#print axioms phase_deriv
#print axioms Cut.fibre
#print axioms Cut.dynamics_ae
#print axioms Cut.history_ae
#print axioms Cut.signed_scale_ae

end ADM.Gowdy.VolumeSubtract
