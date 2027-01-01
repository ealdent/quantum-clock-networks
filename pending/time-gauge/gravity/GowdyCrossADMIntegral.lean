import GowdyCrossADMVariation
import GowdyArealReductionGenerator
import GowdyArealReductionExact

/-! # Differentiating both integrated generators

The paths vary both canonical pairs and log length. The area may also
vary along an arbitrary positive C¹ path through the slice.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Canonical
open Cauchy Real
open ArealCharge (line)
set_option maxHeartbeats 1450000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000

def energyAt (ε R : ℝ) (d j : Data) (ℓ : ℝ) :=
  ε * ∫ x in 0..2*π, energy (exp ℓ) R (d.g x) (d.p x) (deriv d.g x) (j.p x) (deriv j.g x)

def translation (d j : Data) :=
  ∫ x in 0..2*π, flux (d.p x) (deriv d.g x) (j.p x) (deriv j.g x)

theorem translation_eq (d j : Data) :
    translation d j = d.momentum + j.momentum := by
  have hi (a : Data) : Continuous (fun x => a.p x * deriv a.g x) :=
    a.p1.continuous.mul (a.g2.continuous_deriv (by norm_num))
  exact intervalIntegral.integral_add ((hi d).intervalIntegrable _ _)
    ((hi j).intervalIntegrable _ _)

theorem translation_rate (d j e k : Data) :
    HasDerivAt (fun t => translation (line d e t) (line j k t))
      (Data.polar d e + Data.polar j k) 0 := by
  simp_rw [translation_eq]
  exact (ArealCharge.momentum_polar d e).add (ArealCharge.momentum_polar j k)

theorem translation_generator {d j e k : Data} (hd : ArealCharge.Smooth d)
    (hj : ArealCharge.Smooth j) (he : e.Circle) (hk : k.Circle) :
    HasDerivAt (fun t => translation (line d e t) (line j k t))
      (Data.omega (ArealCharge.generator d hd) e +
        Data.omega (ArealCharge.generator j hj) k) 0 := by
  rw [ArealCharge.generator_pair hd he,ArealCharge.generator_pair hj hk]
  exact translation_rate d j e k

private theorem rate_zero {F : Field} {D : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hd : ∀ x, HasDerivAt (fun t => F (t,x)) (D x) 0) :
    HasDerivAt (fun t => ∫ x in 0..2*π, F (t,x)) (∫ x in 0..2*π, D x) 0 := by
  let G : Field := fun z => F (z.1-1,z.2)
  have hg : Smooth1 G := fun _ _ =>
    (hF.comp (show ContDiff ℝ 1 (fun z : ℝ × ℝ => (z.1-1,z.2)) by fun_prop)).contDiffAt
  have ht (x) : dt G (1,x) = D x := by
    let l : ℝ → ℝ := fun t => t - 1
    have hd' : HasDerivAt (fun t => F (t,x)) (D x) (l 1) := by simpa [l] using hd x
    simpa only [dt,G,l,Function.comp_def,mul_one] using
      (hd'.comp 1 ((hasDerivAt_id' (1:ℝ)).sub_const 1)).deriv
  have hv := ArealReduction.total_rate hg (a := 1) one_pos
  have hj : HasDerivAt (fun t => t + (1:ℝ)) 1 0 := (hasDerivAt_id' (0:ℝ)).add_const 1
  have hv' : HasDerivAt (fun t => total G t 0) (total (dt G) 1 0) (0+1) := by simpa using hv
  have hu := hv'.comp 0 hj
  simp only [Function.comp_def,total,zero_add,ht,mul_one] at hu
  simpa only [G,add_sub_cancel_right] using hu

private theorem along_g (d e : Data) :
    ContDiff ℝ 1 (fun z : ℝ × ℝ => (line d e z.1).g z.2) :=
  ((d.g2.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp contDiff_snd).add
    (contDiff_fst.mul ((e.g2.of_le (by norm_num)).comp contDiff_snd))

private theorem along_p (d e : Data) :
    ContDiff ℝ 1 (fun z : ℝ × ℝ => (line d e z.1).p z.2) :=
  (d.p1.comp contDiff_snd).add (contDiff_fst.mul (e.p1.comp contDiff_snd))

private theorem line_dx (d e : Data) (t x : ℝ) :
    deriv (line d e t).g x = deriv d.g x + t * deriv e.g x :=
  ((d.g2.differentiable (by norm_num) x).hasDerivAt.add
    ((e.g2.differentiable (by norm_num) x).hasDerivAt.const_mul t)).deriv

private theorem along_a (d e : Data) :
    ContDiff ℝ 1 (fun z : ℝ × ℝ => deriv (line d e z.1).g z.2) := by
  simp_rw [line_dx]
  have h (u : Data) : ContDiff ℝ 1 (deriv u.g) := u.g2.deriv'
  exact ((h d).comp contDiff_snd).add (contDiff_fst.mul ((h e).comp contDiff_snd))

private theorem along_energy {r l : ℝ → ℝ} (hr : ∀ t, 0 < r t)
    (hr' : ContDiff ℝ 1 r) (hl' : ContDiff ℝ 1 l) (d j e k : Data) :
    ContDiff ℝ 1 (fun z : ℝ × ℝ => energy (exp (l z.1)) (r z.1)
      ((line d e z.1).g z.2) ((line d e z.1).p z.2) (deriv (line d e z.1).g z.2)
      ((line j k z.1).p z.2) (deriv (line j k z.1).g z.2)) := by
  have hL : ContDiff ℝ 1 (fun z : ℝ × ℝ => exp (l z.1)) := (hl'.comp contDiff_fst).exp
  have hR : ContDiff ℝ 1 (fun z : ℝ × ℝ => r z.1) := hr'.comp contDiff_fst
  have hq := along_g d e
  have hp := along_p d e
  have ha := along_a d e
  have hm := along_p j k
  have hw := along_a j k
  have hs : ContDiff ℝ 1 (fun z : ℝ × ℝ => 2 * ((line d e z.1).g z.2 / √(r z.1))) :=
    contDiff_const.mul (hq.div (hR.sqrt (fun z => (hr z.1).ne'))
      (fun z => (sqrt_pos.mpr (hr z.1)).ne'))
  have h₁ := ((hL.pow 2).mul (hq.pow 2)).div (contDiff_const (c := (4:ℝ)) |>.mul (hR.pow 2))
    (fun z => by have := hr z.1; positivity)
  have h₂ := (((hp.pow 2).add (ha.pow 2)).add h₁).div
    (contDiff_const (c := (2:ℝ)) |>.mul hL) (fun z => by positivity)
  have h₃ := ((hR.mul hs.neg.exp).mul (hm.pow 2)).div
    (contDiff_const (c := (2:ℝ)) |>.mul (hL.pow 3)) (fun z => by positivity)
  have h₄ := ((hL.mul hs.exp).mul (hw.pow 2)).div
    (contDiff_const (c := (2:ℝ)) |>.mul hR) (fun z => by have := hr z.1; positivity)
  exact (h₂.add h₃).add h₄

theorem integrated_rate {r l : ℝ → ℝ} {dl dr : ℝ} (hr : ∀ t, 0 < r t)
    (hr' : ContDiff ℝ 1 r) (hl' : ContDiff ℝ 1 l)
    (hl₀ : HasDerivAt l dl 0) (hr₀ : HasDerivAt r dr 0)
    (ε : ℝ) (d j e k : Data) :
    HasDerivAt (fun t => energyAt ε (r t) (line d e t) (line j k t) (l t))
      (ε * ∫ x in 0..2*π, firstVariation (exp (l 0)) (r 0) (d.g x) (d.p x)
        (deriv d.g x) (j.p x) (deriv j.g x) dl dr (e.g x) (e.p x)
        (deriv e.g x) (k.p x) (deriv k.g x)) 0 := by
  refine (rate_zero (along_energy hr hr' hl' d j e k) ?_).const_mul ε
  intro x
  have h (a b : ℝ) : HasDerivAt (fun t => a + t*b) b 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a)
  simp_rw [line_dx]
  simpa only [line,zero_mul,add_zero] using
    energy_deriv (L := fun b => exp (l b)) (t := 0) (exp_pos (l 0)) (hr 0) hl₀.exp hr₀
      (h (d.g x) (e.g x)) (h (d.p x) (e.p x)) (h (deriv d.g x) (deriv e.g x))
      (h (j.p x) (k.p x)) (h (deriv j.g x) (deriv k.g x))

#print axioms energyAt
#print axioms translation
#print axioms translation_eq
#print axioms translation_rate
#print axioms translation_generator
#print axioms integrated_rate
end ADM.Gowdy.Cross.Canonical
