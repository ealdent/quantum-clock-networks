import GowdyCrossADMPeriod
import GowdyArealCanonicalWave

/-! # Canonical Cauchy data of a physical area slice

Both momenta and the common spatial translation constraint are evaluated
on the actual fields. The integrated charge vanishes on periodic solutions.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Canonical
open Cauchy Real
open ArealForm (u)
open ArealCanonical (Q P)
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

def shapeAt (L : ℝ) (ψ : Field) : Field := fun z => ψ (z.1/L,z.2)

def impulseAt (ε L : ℝ) (φ ψ : Field) : Field := fun z => M ε L φ ψ (z.1/L,z.2)

structure Slice (ε L R : ℝ) (φ ψ : Field) (d j : Data) : Prop where
  q : ∀ x, d.g x = Q R (φ (R/L,x))
  p : ∀ x, d.p x = P ε L R (φ (R/L,x)) (u φ (R/L,x))
  y : ∀ x, j.g x = ψ (R/L,x)
  m : ∀ x, j.p x = M ε L φ ψ (R/L,x)

variable {L R ε : ℝ} {φ ψ γ : Field} {d j : Data}

def firstData (ε : ℝ) (hL : 0 < L) (hR : 0 < R) (hφ : Smooth2 φ) : Data :=
  ArealReduction.normalize ε L R (snapshot hφ (div_pos hR hL))

def secondData (ε : ℝ) (hL : 0 < L) (hR : 0 < R) (hφ : Smooth2 φ) (hψ : Smooth2 ψ) :
    Data where
  g x := ψ (R/L,x)
  p x := M ε L φ ψ (R/L,x)
  g2 := (snapshot hψ (div_pos hR hL)).g2
  p1 := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hf := ((hφ.at_point (R/L,x) (div_pos hR hL)).of_le (m := 1) (by norm_num)).comp x
      (f := fun x : ℝ => (R/L,x)) (contDiffAt_const.prodMk contDiffAt_id)
    have hh := (hψ.first_t (R/L,x) (div_pos hR hL)).comp x
      (f := fun x : ℝ => (R/L,x)) (contDiffAt_const.prodMk contDiffAt_id)
    exact contDiffAt_const.mul ((((contDiffAt_const.mul hf).exp).div_const (R/L)).mul hh)

theorem slice_data (ε : ℝ) (hL : 0 < L) (hR : 0 < R) (hφ : Smooth2 φ) (hψ : Smooth2 ψ) :
    Slice ε L R φ ψ (firstData ε hL hR hφ) (secondData ε hL hR hφ hψ) :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem Slice.circle (h : Slice ε L R φ ψ d j) (hL : 0 < L) (hR : 0 < R)
    (hf : Periodic φ) (hh : Periodic ψ) : d.Circle ∧ j.Circle := by
  have ht := div_pos hR hL
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> intro x <;>
    simp only [h.q,h.p,h.y,h.m,M,v,u,hf _ ht x,hh _ ht x,hf.time _ ht x,hh.time _ ht x]

theorem Slice.qx (h : Slice ε L R φ ψ d j) (hL : 0 < L) (hR : 0 < R)
    (hφ : Regular φ) (x : ℝ) :
    deriv d.g x = Q R (dx φ (R/L,x)) := by
  rw [funext h.q]
  exact ArealCanonical.position_dx hL hR hφ x

theorem Slice.yx (h : Slice ε L R φ ψ d j) (x : ℝ) :
    deriv j.g x = dx ψ (R/L,x) := by rw [funext h.y]; rfl

theorem Slice.energy (h : Slice ε L R φ ψ d j) (hL : 0 < L) (hR : 0 < R)
    (hφ : Regular φ) :
    energyAt ε R d j (log L) = ∫ x in 0..2*π, generator ε L φ ψ (R/L,x) := by
  rw [energyAt,exp_log hL,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [h.q,h.p,h.qx hL hR hφ,h.m,h.yx,generator]
  simp only [mul_div_cancel₀ _ hL.ne']

theorem Slice.current (h : Slice ε L R φ ψ d j) (hL : 0 < L) (hR : 0 < R)
    (hφ : Regular φ) (x : ℝ) :
    flux (d.p x) (deriv d.g x) (j.p x) (deriv j.g x) =
      ε * L * (Cross.current φ ψ (R/L,x) + φ (R/L,x) * dx φ (R/L,x) / 2) := by
  rw [h.p,h.qx hL hR hφ,h.m,h.yx]
  simpa only [mul_div_cancel₀ _ hL.ne'] using
    flux_eq ε hL (z := (R/L,x)) (div_pos hR hL) φ ψ

theorem Slice.translation_zero (h : Slice ε L R φ ψ d j) (hL : 0 < L) (hR : 0 < R)
    (hφ : Regular φ) (hγ : Regular γ) (he : Equations φ ψ γ)
    (hf : Periodic φ) (hg : Periodic γ) : translation d j = 0 := by
  have ht := div_pos hR hL
  let b (x : ℝ) := ε * L * (γ (R/L,x) + φ (R/L,x)^2/4)
  have hd (x : ℝ) : HasDerivAt b (flux (d.p x) (deriv d.g x) (j.p x) (deriv j.g x)) x := by
    refine (((hγ.x (R/L,x) ht).add (((hφ.x (R/L,x) ht).pow 2).div_const 4)).const_mul
      (ε*L)).congr_deriv ?_
    rw [h.current hL hR hφ,(he (R/L,x) ht).2.2.2]
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring
  have hc (v : Data) : Continuous (fun x => v.p x * deriv v.g x) :=
    v.p1.continuous.mul (v.g2.continuous_deriv (by norm_num))
  have hb : b (2*π) = b 0 := by
    have hx (u : Field) (hu : Periodic u) : u (R/L,2*π) = u (R/L,0) := by
      simpa only [zero_add] using hu _ ht 0
    simp only [b,hx φ hf,hx γ hg]
  rw [translation,intervalIntegral.integral_eq_sub_of_hasDerivAt (f := b)
    (fun x _ => hd x) (((hc d).add (hc j)).intervalIntegrable _ _),hb,sub_self]

#print axioms shapeAt
#print axioms impulseAt
#print axioms Slice
#print axioms firstData
#print axioms secondData
#print axioms slice_data
#print axioms Slice.circle
#print axioms Slice.qx
#print axioms Slice.yx
#print axioms Slice.energy
#print axioms Slice.current
#print axioms Slice.translation_zero
end ADM.Gowdy.Cross.Canonical
