import GowdyCrossRecoverUnique
import GowdyCrossRecoverRates

/-! # Reconstruction of the two periodic nonlinear waves

The input is a C¹ solution of the four characteristic equations on every
positive strip, with the characteristic trace of two periodic C²/C¹ data
sets. Integrating the first time derivative recovers φ. Its values then
fix the exponential scaling in the time derivative used to recover ψ.
The two compatibility identities propagate the spatial derivatives.
No boundary condition at time zero is used. -/

noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter MeasureTheory Real Set
open scoped Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3000

variable {s t : ℝ} {d e : Cauchy.Data} {u : Bundle} {φ ψ : Field}

def recoverPhi (s : ℝ) (d : Cauchy.Data) (u : Bundle) : Field :=
  integrate s d.g (phiRate u)

def recoverPsi (s : ℝ) (d e : Cauchy.Data) (u : Bundle) : Field :=
  integrate s e.g (psiRate u (recoverPhi s d u))

theorem phi_gradient (hs : 0 < s) (hu : ∀ i, Smooth1 (u i)) (hv : Global u)
    (hi : Starts u s (initial s d e)) :
    Gradient (recoverPhi s d u) (phiRate u) (spacePart u true) := by
  refine integrated_gradient hs (phiRate_smooth hu) (spacePart_smooth hu true)
    (phi_closed hu (hv.transport hu)) ?_
  intro x
  rw [(start_parts hi x).2.1]
  exact (d.g2.differentiable (by norm_num) x).hasDerivAt

theorem psi_gradient (hs : 0 < s) (hu : ∀ i, Smooth1 (u i)) (hv : Global u)
    (hi : Starts u s (initial s d e)) :
    Gradient (recoverPsi s d e u) (psiRate u (recoverPhi s d u))
      (psiSlope u (recoverPhi s d u)) := by
  have hg := phi_gradient hs hu hv hi
  have hφ := hg.smooth (phiRate_smooth hu) (spacePart_smooth hu true)
  refine integrated_gradient hs (psiRate_smooth hu hφ) (psiSlope_smooth hu hφ)
    (psi_closed hu (hv.transport hu) hg) ?_
  intro x
  have ht : recoverPhi s d u (s,x) = d.g x := integrated_trace _ _ _ _
  rw [(initial_rates hi x ht).2.2]
  exact (e.g2.differentiable (by norm_num) x).hasDerivAt

theorem gradient_fields (hg : Gradient φ (phiRate u) (spacePart u true))
    (hk : Gradient ψ (psiRate u φ) (psiSlope u φ)) :
    ∀ i (p : ℝ × ℝ), 0 < p.1 → fields φ ψ i p = u i p := by
  rintro ⟨b,j⟩ p hp
  cases j
  · have ht : dt ψ p = psiRate u φ p := (hk.time p hp).deriv
    have hx : dx ψ p = psiSlope u φ p := (hk.space p hp).deriv
    change exp (φ p - log p.1) * (dt ψ p - speed b * dx ψ p) = u (b,false) p
    rw [ht,hx,psiRate,psiSlope,mul_left_comm (speed b),← mul_sub,unweight,exp_sub_cancel,parts_eq]
  have ht : dt φ p = phiRate u p := (hg.time p hp).deriv
  have hx : dx φ p = spacePart u true p := (hg.space p hp).deriv
  change dt φ p - 1/p.1 - speed b * dx φ p = u (b,true) p
  rw [ht,hx,phiRate,add_sub_cancel_right,parts_eq]

theorem recovered (hs : 0 < s) (hd : d.Circle) (he : e.Circle)
    (hu : ∀ i, Smooth1 (u i)) (hv : Global u) (hi : Starts u s (initial s d e)) :
    Waves (recoverPhi s d u) (recoverPsi s d e u) ∧
    Trace s d e (recoverPhi s d u) (recoverPsi s d e u) ∧
    ∀ i (p : ℝ × ℝ), 0 < p.1 → fields (recoverPhi s d u) (recoverPsi s d e u) i p = u i p := by
  have hg := phi_gradient hs hu hv hi
  have hk := psi_gradient hs hu hv hi
  have hφ := hg.smooth (phiRate_smooth hu) (spacePart_smooth hu true)
  have hψ := hk.smooth (psiRate_smooth hu hφ) (psiSlope_smooth hu hφ)
  have hp : Periodic (recoverPhi s d u) := integrated_periodic hs hd.1 (phiRate_periodic hv)
  have hq : Periodic (recoverPsi s d e u) := integrated_periodic hs he.1 (psiRate_periodic hv hp)
  have hfields := gradient_fields hg hk
  refine ⟨waves_of_fields hφ hψ hp hq hu hv hfields,?_,hfields⟩
  intro x
  have ht : recoverPhi s d u (s,x) = d.g x := integrated_trace _ _ _ _
  have htp : dt (recoverPhi s d u) (s,x) = phiRate u (s,x) := (hg.time (s,x) hs).deriv
  have htq : dt (recoverPsi s d e u) (s,x) = psiRate u (recoverPhi s d u) (s,x) :=
    (hk.time (s,x) hs).deriv
  have hr := initial_rates hi x ht
  refine ⟨ht,?_,integrated_trace _ _ _ _,?_⟩
  · rw [htp,hr.1,mul_div_cancel₀ _ hs.ne']
  rw [htq,hr.2.1,mul_div_cancel₀ _ hs.ne']

theorem recover (hs : 0 < s) (hd : d.Circle) (he : e.Circle)
    (hu : ∀ i, Smooth1 (u i)) (hv : Global u) (hi : Starts u s (initial s d e)) :
    ∃ φ ψ : Field, Waves φ ψ ∧ Trace s d e φ ψ ∧
      ∀ i (p : ℝ × ℝ), 0 < p.1 → fields φ ψ i p = u i p :=
  ⟨recoverPhi s d u,recoverPsi s d e u,recovered hs hd he hu hv hi⟩

#print axioms recoverPhi
#print axioms recoverPsi
#print axioms phi_gradient
#print axioms psi_gradient
#print axioms gradient_fields
#print axioms recovered
#print axioms recover

end ADM.Gowdy.Cross.Char
