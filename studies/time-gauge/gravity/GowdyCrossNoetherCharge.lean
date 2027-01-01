import GowdyCrossNoetherLocal

/-! # Conserved charges on the periodic cylinder

J is the shift charge. N is the dilation charge. The difference between
N and the zero Fourier component of T φ_T is the nonlinear exchange term.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Noether
open Real Canonical Set
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

def circle (f : Field) (t : ℝ) := ∫ x in 0..2*π, f (t,x)
def J (φ ψ : Field) := circle (shift φ ψ)
def N (φ ψ : Field) := circle (dilation φ ψ)
def transfer (φ ψ : Field) := circle (exchange φ ψ)

variable {φ ψ D F : Field} {s t : ℝ}

theorem J_eq (φ ψ : Field) (t : ℝ) :
    J φ ψ t = ∫ x in 0..2*π, t * weight φ (t,x) * dt ψ (t,x) := by
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [shift,momentum]
  ring

theorem N_eq (φ ψ : Field) (t : ℝ) :
    N φ ψ t = ∫ x in 0..2*π, t * dt φ (t,x) -
      t * weight φ (t,x) * dt ψ (t,x) * ψ (t,x) := by
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [dilation,exchange,shift,momentum]
  ring

theorem transfer_eq (φ ψ : Field) (t : ℝ) :
    transfer φ ψ t = ∫ x in 0..2*π, t * weight φ (t,x) * dt ψ (t,x) * ψ (t,x) := by
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [exchange,shift,momentum]
  ring

theorem circle_rate (hD : Smooth1 D) (ht : 0 < t) :
    HasDerivAt (circle D) (circle (dt D) t) t := by
  simpa only [circle,total,zero_add] using ArealReduction.total_rate hD ht

theorem circle_cont (hD : Smooth1 D) (ht : 0 < t) : ContinuousAt (circle D) t :=
  (circle_rate hD ht).continuousAt

theorem periodic_gradient (hφ : Regular φ) (hf : Periodic φ) : Periodic (gradient φ) :=
  fun t ht x => by simp only [gradient,hf.space hφ t ht x]

theorem periodic_shiftFlux (hψ : Regular ψ) (hf : Periodic φ) (hh : Periodic ψ) :
    Periodic (shiftFlux φ ψ) :=
  fun t ht x => by simp only [shiftFlux,weight,hf t ht x,periodic_gradient hψ hh t ht x]

theorem periodic_exchangeFlux (hψ : Regular ψ) (hf : Periodic φ) (hh : Periodic ψ) :
    Periodic (exchangeFlux φ ψ) :=
  fun t ht x => by simp only [exchangeFlux,periodic_shiftFlux hψ hf hh t ht x,hh t ht x]

theorem periodic_dilationFlux (hφ : Regular φ) (hψ : Regular ψ)
    (hf : Periodic φ) (hh : Periodic ψ) : Periodic (dilationFlux φ ψ) :=
  fun t ht x => by
    simp only [dilationFlux,periodic_gradient hφ hf t ht x,periodic_exchangeFlux hψ hf hh t ht x]

theorem balance_rate (hD : Smooth1 D) (hF : Smooth1 F) (hP : Periodic F)
    (ht : 0 < t) :
    HasDerivAt (circle D) (∫ x in 0..2*π, dt D (t,x) - dx F (t,x)) t := by
  have hc := space_cont hF.dx_cont ht
  have hh : F (t,2*π) = F (t,0) := by simpa only [zero_add] using hP t ht 0
  rw [intervalIntegral.integral_sub ((space_cont hD.dt_cont ht).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => F (t,x))
      (fun x _ => hF.x (t,x) ht) (hc.intervalIntegrable _ _),hh,sub_self,sub_zero]
  exact circle_rate hD ht

theorem conserved (hD : Smooth1 D) (hF : Smooth1 F) (hP : Periodic F)
    (h : ∀ p : ℝ × ℝ, 0 < p.1 → dt D p = dx F p) (hs : 0 < s) (ht : 0 < t) :
    circle D t = circle D s := by
  have hd (u : ℝ) (hu : 0 < u) : HasDerivAt (circle D) 0 u := by
    refine (balance_rate hD hF hP hu).congr_deriv ?_
    simp [fun x => h (u,x) hu]
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := circle D)
    (f' := fun _ => (0:ℝ)) (fun u hu => hd u (time_pos hs ht hu)) intervalIntegrable_const
  simpa [sub_eq_zero] using hi.symm

theorem J_conserved (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hw : Waves φ ψ)
    (hf : Periodic φ) (hh : Periodic ψ) (hs : 0 < s) (ht : 0 < t) :
    J φ ψ t = J φ ψ s :=
  conserved (shift_smooth hφ hψ) (shiftFlux_smooth hφ hψ)
    (periodic_shiftFlux hψ.regular hf hh) (fun _ hp => local_shift hφ hψ hw hp) hs ht

theorem N_conserved (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hw : Waves φ ψ)
    (hf : Periodic φ) (hh : Periodic ψ) (hs : 0 < s) (ht : 0 < t) :
    N φ ψ t = N φ ψ s :=
  conserved (dilation_smooth hφ hψ) (dilationFlux_smooth hφ hψ)
    (periodic_dilationFlux hφ.regular hψ.regular hf hh)
    (fun _ hp => local_dilation hφ hψ hw hp) hs ht

theorem momentum_eq (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (ht : 0 < t) :
    circle (momentum φ) t = N φ ψ t + transfer φ ψ t := by
  unfold N transfer circle dilation
  rw [intervalIntegral.integral_sub
    ((space_cont (momentum_smooth hφ).cont ht).intervalIntegrable _ _)
    ((space_cont (exchange_smooth hφ hψ).cont ht).intervalIntegrable _ _),sub_add_cancel]

theorem momentum_rate (hφ : Smooth2 φ) (hw : Waves φ ψ) (hf : Periodic φ) (ht : 0 < t) :
    HasDerivAt (circle (momentum φ)) (t * circle (source φ ψ) t) t := by
  refine (balance_rate (momentum_smooth hφ) (gradient_smooth hφ)
    (periodic_gradient hφ.regular hf) ht).congr_deriv ?_
  rw [circle,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [momentum_divergence hφ.regular (p := (t,x)) ht,
    show wave φ (t,x) = source φ ψ (t,x) from sub_eq_zero.mp (hw (t,x) ht).1]

theorem transfer_rate (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hw : Waves φ ψ)
    (hf : Periodic φ) (hh : Periodic ψ) (ht : 0 < t) :
    HasDerivAt (transfer φ ψ) (t * circle (source φ ψ) t) t := by
  refine (balance_rate (exchange_smooth hφ hψ) (exchangeFlux_smooth hφ hψ)
    (periodic_exchangeFlux hψ.regular hf hh) ht).congr_deriv ?_
  rw [circle,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [exchange_divergence hφ hψ (p := (t,x)) ht,(hw (t,x) ht).2,mul_zero,zero_mul,add_zero]

#print axioms circle
#print axioms J
#print axioms N
#print axioms transfer
#print axioms J_eq
#print axioms N_eq
#print axioms transfer_eq
#print axioms circle_rate
#print axioms circle_cont
#print axioms periodic_gradient
#print axioms periodic_shiftFlux
#print axioms periodic_exchangeFlux
#print axioms periodic_dilationFlux
#print axioms balance_rate
#print axioms conserved
#print axioms J_conserved
#print axioms N_conserved
#print axioms momentum_eq
#print axioms momentum_rate
#print axioms transfer_rate
end ADM.Gowdy.Cross.Noether
