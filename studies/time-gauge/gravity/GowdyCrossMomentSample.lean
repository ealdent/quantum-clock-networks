import GowdyCrossMomentBase

/-! # Original canonical data at fixed areal time

Here p = ε L T φ_T and M = ε L T weight φ ψ_T. The second pair is
already in the normalization of Canonical.Slice. The first pair is
taken before its area-dependent oscillator transformation. -/

noncomputable section
namespace ADM.Gowdy.Cross.Moment
open Real Cauchy
open OrbitFourier (mean)
open ArealMean (center center_deriv center_means totalP totalP_eq)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 3000

variable {ε L R T : ℝ} {d j : Data} {φ ψ γ : Field}

structure Sample (ε L T : ℝ) (φ ψ : Field) (d j : Data) : Prop where
  q : ∀ x, d.g x = φ (T,x)
  p : ∀ x, d.p x = ε * L * (T * dt φ (T,x))
  y : ∀ x, j.g x = ψ (T,x)
  impulse : ∀ x, j.p x = Canonical.M ε L φ ψ (T,x)

theorem sample (ε L : ℝ) (ht : 0 < T) (hφ : Smooth2 φ) (hψ : Smooth2 ψ) :
    ∃ d j : Data, Sample ε L T φ ψ d j := by
  let d : Data :=
    { g := (snapshot hφ ht).g
      p := fun x => ε * L * (snapshot hφ ht).p x
      g2 := (snapshot hφ ht).g2
      p1 := contDiff_const.mul (snapshot hφ ht).p1 }
  have hm : ContDiff ℝ 1 (fun x => Canonical.M ε L φ ψ (T,x)) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hd := ((hφ.at_point (T,x) ht).of_le (m := 1) (by norm_num)).comp x
      (f := fun x : ℝ => (T,x)) (contDiffAt_const.prodMk contDiffAt_id)
    have hj := (hψ.first_t (T,x) ht).comp x
      (f := fun x : ℝ => (T,x)) (contDiffAt_const.prodMk contDiffAt_id)
    exact contDiffAt_const.mul ((((contDiffAt_const.mul hd).exp).div_const T).mul hj)
  let j : Data := ⟨(snapshot hψ ht).g,fun x => Canonical.M ε L φ ψ (T,x),(snapshot hψ ht).g2,hm⟩
  exact ⟨d,j,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem Sample.unique (h : Sample ε L T φ ψ d j) {e k : Data} (h' : Sample ε L T φ ψ e k) :
    d = e ∧ j = k :=
  ⟨Data.ext (fun x => (h.q x).trans (h'.q x).symm) (fun x => (h.p x).trans (h'.p x).symm),
   Data.ext (fun x => (h.y x).trans (h'.y x).symm)
    (fun x => (h.impulse x).trans (h'.impulse x).symm)⟩

theorem Sample.circle (h : Sample ε L T φ ψ d j) (ht : 0 < T)
    (hf : Periodic φ) (hg : Periodic ψ) : d.Circle ∧ j.Circle := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> intro x <;>
    simp only [h.q,h.p,h.y,h.impulse,Canonical.M,Canonical.v,hf T ht x,hg T ht x,
      hf.time T ht x,hg.time T ht x]

theorem Sample.qx (h : Sample ε L T φ ψ d j) (x : ℝ) : deriv d.g x = dx φ (T,x) := by
  rw [funext h.q]
  rfl

theorem Sample.yx (h : Sample ε L T φ ψ d j) (x : ℝ) : deriv j.g x = dx ψ (T,x) := by
  rw [funext h.y]
  rfl

theorem Sample.impulse_eq (h : Sample ε L T φ ψ d j) (ht : 0 < T) (x : ℝ) :
    j.p x = ε * L * (T * weight φ (T,x) * dt ψ (T,x)) := by
  rw [h.impulse,Canonical.M,Canonical.v,weight]
  dsimp only
  field_simp

theorem Sample.P_eq (h : Sample ε L T φ ψ d j) (ht : 0 < T) :
    P d j = ε * L * (∫ x in 0..2*π, T * dt φ (T,x) -
      T * weight φ (T,x) * dt ψ (T,x) * ψ (T,x)) := by
  rw [Moment.P_eq,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [h.p,h.impulse_eq ht,h.y]
  ring

theorem Sample.D_eq (h : Sample ε L T φ ψ d j) (ht : 0 < T) :
    D (shape d j) = ε * L * (∫ x in 0..2*π, T * weight φ (T,x) * dt ψ (T,x) * ψ (T,x)) := by
  rw [D_shape,D,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [h.impulse_eq ht,h.y,mul_assoc]

theorem Sample.translation (h : Sample ε L T φ ψ d j) (ht : 0 < T) :
    Canonical.translation d j = ε * L * Canonical.charge φ ψ T := by
  rw [Canonical.translation,Canonical.charge,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [Canonical.flux,h.p,h.qx,h.impulse_eq ht,h.yx,current,Gowdy.flux,Gowdy.flux]
  dsimp only
  ring

theorem Sample.normalized_translation (h : Sample ε L (R/L) φ ψ d j) {e k : Data}
    (hc : Canonical.Slice ε L R φ ψ e k) (hL : 0 < L) (hR : 0 < R)
    (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hf : Periodic φ) :
    Canonical.translation e k = Canonical.translation d j :=
  (hc.charge_eq hL hR hφ hψ hf).trans (h.translation (div_pos hR hL)).symm

#print axioms Sample
#print axioms Sample.q
#print axioms Sample.p
#print axioms Sample.y
#print axioms Sample.impulse
#print axioms sample
#print axioms Sample.unique
#print axioms Sample.circle
#print axioms Sample.qx
#print axioms Sample.yx
#print axioms Sample.impulse_eq
#print axioms Sample.P_eq
#print axioms Sample.D_eq
#print axioms Sample.translation
#print axioms Sample.normalized_translation

end ADM.Gowdy.Cross.Moment
