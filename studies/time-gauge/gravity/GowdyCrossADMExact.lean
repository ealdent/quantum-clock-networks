import GowdyCrossADMScale

/-! # The exact integral of the ADM canonical form

A moving path is sampled at fixed x. The endpoint potential is integrated
before differentiation. The two wave canonical pairs and the global scale
pair all retain their spatially constant components.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Canonical
open Cauchy Real
open ArealCanonical (Q P)
open ArealForm (u)
open ArealReduction (piAt)
set_option maxHeartbeats 1600000
set_option maxRecDepth 3400

def endIntegral (l T : ℝ → ℝ) (f g : ℝ → Field) (b : ℝ) :=
  ∫ x in 0..2*π, endpoint l T f g x b

def qVelocity (l T : ℝ → ℝ) (f h g : ℝ → Field) (a x : ℝ) :=
  deriv (fun b => Q (clock l T f h g x b) (f b (T b,x))) a

def yVelocity (T : ℝ → ℝ) (h : ℝ → Field) (a x : ℝ) :=
  deriv (fun b => h b (T b,x)) a

variable {l T : ℝ → ℝ} {f h g : ℝ → Field} {d j : Data} {ε a dl dT : ℝ}

theorem endIntegral_deriv (ha : 0 < a)
    (hs : Smooth1 (fun z => endpoint l T f g z.2 z.1)) :
    HasDerivAt (endIntegral l T f g) (∫ x in 0..2*π, deriv (endpoint l T f g x) a) a := by
  simpa only [total,zero_add,dt,endIntegral] using ArealReduction.total_rate hs ha

theorem generator_cont (ε L t : ℝ) {φ ψ : Field} (ht : 0 < t)
    (hφ : Regular φ) (hψ : Regular ψ) :
    Continuous (fun x => generator ε L φ ψ (t,x)) := by
  have hq : Continuous (fun x => φ (t,x)) :=
    continuous_iff_continuousAt.mpr fun x => (hφ.x (t,x) ht).continuousAt
  have hp : Continuous (fun x => dt φ (t,x)) :=
    continuous_iff_continuousAt.mpr fun x => (hφ.xt (t,x) ht).continuousAt
  have hw : Continuous (fun x => dx φ (t,x)) :=
    continuous_iff_continuousAt.mpr fun x => (hφ.xx (t,x) ht).continuousAt
  have hm : Continuous (fun x => dt ψ (t,x)) :=
    continuous_iff_continuousAt.mpr fun x => (hψ.xt (t,x) ht).continuousAt
  have hs : Continuous (fun x => dx ψ (t,x)) :=
    continuous_iff_continuousAt.mpr fun x => (hψ.xx (t,x) ht).continuousAt
  have H (q p w m s : ℝ → ℝ) (hq : Continuous q) (hp : Continuous p) (hw : Continuous w)
      (hm : Continuous m) (hs : Continuous s) :
      Continuous (fun x => ε * energy L (L*t) (Q (L*t) (q x))
        (P ε L (L*t) (q x) (t*p x)) (Q (L*t) (w x))
        (ε * L * (exp (2*q x) / t * m x)) (s x)) := by
    unfold energy ArealCanonical.energy motion gradient Q P
    fun_prop
  exact H _ _ _ _ _ hq hp hw hm hs

theorem logMomentum_cont (ε L t : ℝ) {φ γ : Field} (ht : 0 < t)
    (hφ : Regular φ) (hγ : Regular γ) :
    Continuous (fun x => logMomentum ε L (γ (t,x)) (φ (t,x)) (u φ (t,x))) := by
  have hq : Continuous (fun x => φ (t,x)) :=
    continuous_iff_continuousAt.mpr fun x => (hφ.x (t,x) ht).continuousAt
  have hp : Continuous (fun x => dt φ (t,x)) :=
    continuous_iff_continuousAt.mpr fun x => (hφ.xt (t,x) ht).continuousAt
  have hg : Continuous (fun x => γ (t,x)) :=
    continuous_iff_continuousAt.mpr fun x => (hγ.x (t,x) ht).continuousAt
  exact continuous_const.mul (((hg.add (continuous_const.mul hp)).sub continuous_const).add
    ((hq.pow 2).div_const 4))

theorem integrated_action (ha : 0 < a) (hε : ε^2 = 1) (ht : 0 < T a) (hL : 0 < l a)
    (hφ : Regular (f a)) (hψ : Regular (h a)) (hγ : Regular (g a))
    (he : Equations (f a) (h a) (g a))
    (s : Slice ε (l a) (l a*T a) (f a) (h a) d j)
    (hl : HasDerivAt l dl a) (hT : HasDerivAt T dT a)
    (hf : ∀ x, DifferentiableAt ℝ (fun b => f b (T b,x)) a)
    (hh : ∀ x, DifferentiableAt ℝ (fun b => h b (T b,x)) a)
    (hg : ∀ x, DifferentiableAt ℝ (fun b => g b (T b,x)) a)
    (hq : Continuous (qVelocity l T f h g a)) (hy : Continuous (yVelocity T h a))
    (hs : Smooth1 (fun z => endpoint l T f g z.2 z.1)) :
    (∫ x in 0..2*π, pull ε l T f h g a x) + ε * deriv (endIntegral l T f g) a =
      (∫ x in 0..2*π, d.p x * qVelocity l T f h g a x + j.p x * yVelocity T h a x) +
        piAt ε (l a) (f a) (g a) (l a*T a) * deriv (fun b => log (l b)) a -
        energyAt ε (l a*T a) d j (log (l a)) * (dl * T a + l a * dT) := by
  let W (x : ℝ) := d.p x * qVelocity l T f h g a x + j.p x * yVelocity T h a x
  let J (x : ℝ) := logMomentum ε (l a) (g a (T a,x)) (f a (T a,x)) (u (f a) (T a,x)) *
    deriv (fun b => log (l b)) a
  let H (x : ℝ) := generator ε (l a) (f a) (h a) (T a,x) * (dl * T a + l a * dT)
  let B (x : ℝ) := ε * deriv (endpoint l T f g x) a
  have hW : Continuous W := (d.p1.continuous.mul hq).add (j.p1.continuous.mul hy)
  have hJ : Continuous J := (logMomentum_cont ε (l a) (T a) ht hφ hγ).mul continuous_const
  have hH : Continuous H := (generator_cont ε (l a) (T a) ht hφ hψ).mul continuous_const
  have hB : Continuous B := continuous_const.mul (space_cont hs.dt_cont ha)
  have heq (x : ℝ) : pull ε l T f h g a x + B x = W x + J x - H x := by
    have hv := action hε ht hL hφ hψ hγ he hl hT (hf x).hasDerivAt (hh x).hasDerivAt
      (hg x).hasDerivAt (clock_deriv ht hL hl hT f h g x)
    simp only [W,J,H,B,qVelocity,yVelocity,s.p,s.m,mul_div_cancel_left₀ _ hL.ne']
    exact hv
  have hP : Continuous (pull ε l T f h g a) :=
    (((hW.add hJ).sub hH).sub hB).congr (fun x => (eq_sub_of_add_eq (heq x)).symm)
  rw [(endIntegral_deriv ha hs).deriv,piAt_eq,s.energy hL (mul_pos hL ht) hφ,
    mul_div_cancel_left₀ _ hL.ne',← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_mul_const,← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_add (hP.intervalIntegrable _ _) (hB.intervalIntegrable _ _),
    ← intervalIntegral.integral_add (hW.intervalIntegrable _ _) (hJ.intervalIntegrable _ _),
    ← intervalIntegral.integral_sub ((hW.add hJ).intervalIntegrable _ _) (hH.intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun x _ => heq x

#print axioms endIntegral
#print axioms qVelocity
#print axioms yVelocity
#print axioms endIntegral_deriv
#print axioms generator_cont
#print axioms logMomentum_cont
#print axioms integrated_action
end ADM.Gowdy.Cross.Canonical
