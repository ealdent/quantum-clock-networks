import GowdyCrossADMSlice

/-! # The two nonlinear wave equations are the area Hamilton equations

An off-shell computation expresses the two momentum residuals as nonzero
multiples of the two waves. No polarized field equation is used.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Canonical
open Cauchy Real
open ArealCanonical (Q P position)
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000

variable {L R ε : ℝ} {φ ψ : Field} {d j : Data}

theorem Slice.position_rate (h : Slice ε L R φ ψ d j)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R)
    (hφ : Regular φ) (x : ℝ) :
    HasDerivAt (fun r => position L φ (r,x)) (ε * dP L (d.p x)) R := by
  rw [dP,h.p,← mul_div_assoc]
  exact ArealCanonical.position_r hε hL hR hφ x

theorem Slice.shape_rate (h : Slice ε L R φ ψ d j)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R)
    (hψ : Regular ψ) (x : ℝ) :
    HasDerivAt (fun r => shapeAt L ψ (r,x)) (ε * dM L R (d.g x) (j.p x)) R := by
  refine (ArealCanonical.profile_r hL hR hψ x).congr_deriv ?_
  rw [dM,h.q,h.m,q_cancel hR,exp_neg,M,v]
  have he := exp_pos (2 * φ (R/L,x))
  dsimp only
  field_simp
  rw [hε]
  ring

theorem Slice.forceP_eq (h : Slice ε L R φ ψ d j)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R)
    (hφ : Regular φ) (x : ℝ) :
    forceP L R d j x = Q R (dx (dx φ) (R/L,x))/L - L*d.g x/(4*R^2) +
      √R/L * weight φ (R/L,x) * (dt ψ (R/L,x)^2 - dx ψ (R/L,x)^2) := by
  have h₁ : deriv (gradA L d) x = Q R (dx (dx φ) (R/L,x))/L := by
    unfold gradA dA
    simp_rw [h.qx hL hR hφ]
    exact (((hφ.xx (R/L,x) (div_pos hR hL)).const_mul (√R)).div_const L).deriv
  have hm := motion_eq hε hL (z := (R/L,x)) (div_pos hR hL) φ ψ
  have hw := gradient_eq hL (z := (R/L,x)) (div_pos hR hL) φ ψ
  simp only [mul_div_cancel₀ _ hL.ne'] at hm hw
  rw [forceP,h₁,dQ,h.q,h.m,h.yx,hm,hw]
  have hs := sqrt_pos.mpr hR
  field_simp
  ring_nf
  rw [sq_sqrt hR.le]
  ring

theorem Slice.forceM_eq (h : Slice ε L R φ ψ d j)
    (hL : 0 < L) (hR : 0 < R) (hφ : Regular φ) (hψ : Regular ψ) (x : ℝ) :
    forceM L R d j x = exp (2 * φ (R/L,x))/(R/L) *
      (dx (dx ψ) (R/L,x) + 2 * dx φ (R/L,x) * dx ψ (R/L,x)) := by
  unfold forceM gradW dW
  simp_rw [h.q,q_cancel hR,h.yx]
  have ht := div_pos hR hL
  have hd := (((((hφ.x (R/L,x) ht).const_mul 2).exp).const_mul L).mul
    (hψ.xx (R/L,x) ht)).div_const R
  refine hd.deriv.trans ?_
  dsimp only
  field_simp
  ring

theorem Slice.momentum_residual (h : Slice ε L R φ ψ d j)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) (hφ : Regular φ) (x : ℝ) :
    HasDerivAt (fun r => ArealCanonical.momentum ε L φ (r,x))
      (ε * forceP L R d j x + ε * (√R/L) * first φ ψ (R/L,x)) R := by
  have hs := sqrt_pos.mpr hR
  have hc := (hasDerivAt_const R (ε*L)).div (Real.hasDerivAt_sqrt hR.ne') hs.ne'
  have ht := (hasDerivAt_id' R).div_const L
  have hd := (ht.mul ((hφ.tt (R/L,x) (div_pos hR hL)).comp R ht)).add
    ((ArealCanonical.profile_r hL hR hφ x).div_const 2)
  refine (hc.mul hd).congr_deriv ?_
  rw [h.forceP_eq hε hL hR hφ,h.q,first,wave]
  simp only [Pi.add_apply,Pi.mul_apply,Pi.div_apply,Function.comp_apply,Q,zero_mul,zero_sub,
    sq_sqrt hR.le]
  field_simp
  rw [sq_sqrt hR.le]
  ring

theorem Slice.impulse_residual (h : Slice ε L R φ ψ d j)
    (hL : 0 < L) (hR : 0 < R) (hφ : Regular φ) (hψ : Regular ψ) (x : ℝ) :
    HasDerivAt (fun r => impulseAt ε L φ ψ (r,x))
      (ε * forceM L R d j x + ε * (exp (2 * φ (R/L,x))/(R/L)) *
        second φ ψ (R/L,x)) R := by
  have ht := (hasDerivAt_id' R).div_const L
  have he := ((ArealCanonical.profile_r hL hR hφ x).const_mul 2).exp
  have hd := ((he.div ht (div_pos hR hL).ne').mul
    ((hψ.tt (R/L,x) (div_pos hR hL)).comp R ht)).const_mul (ε*L)
  refine hd.congr_deriv ?_
  rw [h.forceM_eq hL hR hφ hψ,second,wave]
  simp only [Pi.div_apply,Function.comp_apply]
  field_simp
  ring

def EvolvesAt (ε L R : ℝ) (φ ψ : Field) (d j : Data) (x : ℝ) :=
  HasDerivAt (fun r => position L φ (r,x)) (ε * dP L (d.p x)) R ∧
  HasDerivAt (fun r => ArealCanonical.momentum ε L φ (r,x)) (ε * forceP L R d j x) R ∧
  HasDerivAt (fun r => shapeAt L ψ (r,x)) (ε * dM L R (d.g x) (j.p x)) R ∧
  HasDerivAt (fun r => impulseAt ε L φ ψ (r,x)) (ε * forceM L R d j x) R

theorem Slice.hamilton_iff (h : Slice ε L R φ ψ d j)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) (hφ : Regular φ) (hψ : Regular ψ) (x : ℝ) :
    EvolvesAt ε L R φ ψ d j x ↔ first φ ψ (R/L,x) = 0 ∧ second φ ψ (R/L,x) = 0 := by
  have hp := h.momentum_residual hε hL hR hφ x
  have hm := h.impulse_residual hL hR hφ hψ x
  constructor
  · rintro ⟨_,hp',_,hm'⟩
    have hn : ε ≠ 0 := fun he => by simp [he] at hε
    have h₁ := hp.unique hp'
    have h₂ := hm.unique hm'
    rw [add_eq_left] at h₁ h₂
    exact ⟨(mul_eq_zero.mp h₁).resolve_left (mul_ne_zero hn (by positivity)),
      (mul_eq_zero.mp h₂).resolve_left (mul_ne_zero hn (by positivity))⟩
  · rintro ⟨hf,hg⟩
    rw [hf,mul_zero,add_zero] at hp
    rw [hg,mul_zero,add_zero] at hm
    exact ⟨h.position_rate hε hL hR hφ x,hp,h.shape_rate hε hL hR hψ x,hm⟩

#print axioms Slice.position_rate
#print axioms Slice.shape_rate
#print axioms Slice.forceP_eq
#print axioms Slice.forceM_eq
#print axioms Slice.momentum_residual
#print axioms Slice.impulse_residual
#print axioms EvolvesAt
#print axioms Slice.hamilton_iff
end ADM.Gowdy.Cross.Canonical
