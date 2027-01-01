import GowdyCrossADMIntegral

/-! # Periodic integration by parts in both canonical pairs

At fixed physical area the scale variation pairs with the partial
derivative in log length. The two field variations pair with a single
Hamiltonian vector field.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Canonical
open Cauchy Real
open ArealCharge (line)
set_option maxHeartbeats 1450000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000

def scaleSlope (L R : ℝ) (d j : Data) (x : ℝ) :=
  dLog L R (d.g x) (d.p x) (deriv d.g x) (j.p x) (deriv j.g x)

def gradA (L : ℝ) (d : Data) (x : ℝ) := dA L (deriv d.g x)
def gradW (L R : ℝ) (d j : Data) (x : ℝ) := dW L R (d.g x) (deriv j.g x)

def forceP (L R : ℝ) (d j : Data) (x : ℝ) :=
  deriv (gradA L d) x - dQ L R (d.g x) (j.p x) (deriv j.g x)

def forceM (L R : ℝ) (d j : Data) (x : ℝ) := deriv (gradW L R d j) x

def pairing (L R : ℝ) (d j e k : Data) (x : ℝ) :=
  dP L (d.p x) * e.p x - forceP L R d j x * e.g x +
  dM L R (d.g x) (j.p x) * k.p x - forceM L R d j x * k.g x

def velocityPair (ε L R : ℝ) (d j e k : Data) :=
  ε * ∫ x in 0..2*π, pairing L R d j e k x

variable {L R : ℝ} {d j e k : Data}

theorem scale_cont (L R : ℝ) (d j : Data) : Continuous (scaleSlope L R d j) := by
  have hg := d.g2.continuous
  have hp := d.p1.continuous
  have ha := d.g2.continuous_deriv (by norm_num)
  have hm := j.p1.continuous
  have hw := j.g2.continuous_deriv (by norm_num)
  unfold scaleSlope dLog motion gradient
  fun_prop

theorem gradA_smooth (L : ℝ) (d : Data) : ContDiff ℝ 1 (gradA L d) := by
  have ha : ContDiff ℝ 1 (deriv d.g) := d.g2.deriv'
  exact ha.div_const L

theorem gradW_smooth (L R : ℝ) (d j : Data) : ContDiff ℝ 1 (gradW L R d j) := by
  have hw : ContDiff ℝ 1 (deriv j.g) := j.g2.deriv'
  have hg : ContDiff ℝ 1 d.g := d.g2.of_le (by norm_num)
  exact ((contDiff_const.mul (contDiff_const.mul (hg.div_const √R)).exp).mul hw).div_const R

theorem pairing_cont (L R : ℝ) (d j e k : Data) : Continuous (pairing L R d j e k) := by
  have hg := d.g2.continuous
  have hp := d.p1.continuous
  have hm := j.p1.continuous
  have hw := j.g2.continuous_deriv (by norm_num)
  have ht := (gradA_smooth L d).continuous_deriv le_rfl
  have hu := (gradW_smooth L R d j).continuous_deriv le_rfl
  have he := e.g2.continuous
  have he' := e.p1.continuous
  have hk := k.g2.continuous
  have hk' := k.p1.continuous
  unfold pairing forceP forceM dQ dP dM motion gradient
  fun_prop

theorem periodic_parts (hd : d.Circle) (hj : j.Circle) (he : e.Circle) (hk : k.Circle)
    (L R dl : ℝ) :
    (∫ x in 0..2*π, firstVariation L R (d.g x) (d.p x) (deriv d.g x) (j.p x)
      (deriv j.g x) dl 0 (e.g x) (e.p x) (deriv e.g x) (k.p x) (deriv k.g x)) =
    (∫ x in 0..2*π, scaleSlope L R d j x) * dl + ∫ x in 0..2*π, pairing L R d j e k x := by
  let b : ℝ → ℝ := fun x => gradA L d x * e.g x + gradW L R d j x * k.g x
  have hb : ContDiff ℝ 1 b :=
    ((gradA_smooth L d).mul (e.g2.of_le (by norm_num))).add
      ((gradW_smooth L R d j).mul (k.g2.of_le (by norm_num)))
  have h₀ : b (2*π) = b 0 := by
    simpa only [b,gradA,gradW,zero_add] using
      (show b (0+2*π) = b 0 by
        simp only [b,gradA,gradW,he.1 0,hk.1 0,hd.1 0,Data.periodic_deriv hd.1 0,
          Data.periodic_deriv hj.1 0])
  have hx := hb.continuous_deriv le_rfl
  have h₁ : (∫ x in 0..2*π, deriv b x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := b)
      (fun x _ => (hb.differentiable le_rfl x).hasDerivAt) (hx.intervalIntegrable _ _),
      h₀,sub_self]
  have h₁' (y : ℝ) : y = y + ∫ x in 0..2*π, deriv b x := by rw [h₁,add_zero]
  have hS := (scale_cont L R d j).mul (continuous_const (y := dl))
  have hP := pairing_cont L R d j e k
  rw [← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_add (hS.intervalIntegrable _ _) (hP.intervalIntegrable _ _),
    h₁' (∫ x in 0..2*π, scaleSlope L R d j x * dl + pairing L R d j e k x),
    ← intervalIntegral.integral_add ((hS.add hP).intervalIntegrable _ _)
      (hx.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have hb' : HasDerivAt b (deriv (gradA L d) x * e.g x + gradA L d x * deriv e.g x +
      (deriv (gradW L R d j) x * k.g x + gradW L R d j x * deriv k.g x)) x :=
    ((((gradA_smooth L d).differentiable le_rfl x).hasDerivAt).mul
      (e.g2.differentiable (by norm_num) x).hasDerivAt).add
    ((((gradW_smooth L R d j).differentiable le_rfl x).hasDerivAt).mul
      (k.g2.differentiable (by norm_num) x).hasDerivAt)
  rw [hb'.deriv,firstVariation,scaleSlope,pairing,forceP,forceM]
  unfold gradA gradW
  ring

theorem scale_rate (hL : 0 < L) (hR : 0 < R) (ε : ℝ) (d j : Data) :
    HasDerivAt (energyAt ε R d j) (ε * ∫ x in 0..2*π, scaleSlope L R d j x) (log L) := by
  have hz (v : Data) (t : ℝ) : line v ArealCharge.zero t = v :=
    Data.ext (fun _ => by simp [line,ArealCharge.zero]) (fun _ => by simp [line,ArealCharge.zero])
  have he := integrated_rate (r := fun _ => R) (l := fun t => t + log L)
    (fun _ => hR) contDiff_const (contDiff_id.add contDiff_const)
    ((hasDerivAt_id' (0:ℝ)).add_const (log L)) (hasDerivAt_const _ _) ε d j
    ArealCharge.zero ArealCharge.zero
  simp only [hz] at he
  simp only [firstVariation,zero_add,exp_log hL,ArealCharge.zero,deriv_const',
    mul_zero,add_zero,mul_one] at he
  let l : ℝ → ℝ := fun t => t - log L
  have he' : HasDerivAt (fun t => energyAt ε R d j (t + log L))
      (ε * ∫ x in 0..2*π, scaleSlope L R d j x) (l (log L)) := by
    simpa only [l,sub_self] using he
  have ht := he'.comp (log L) ((hasDerivAt_id' (log L)).sub_const (log L))
  simpa only [l,Function.comp_def,sub_add_cancel,mul_one] using ht

theorem first_variation (hL : 0 < L) (hR : 0 < R)
    (hd : d.Circle) (hj : j.Circle) (he : e.Circle) (hk : k.Circle) (ε dl : ℝ) :
    HasDerivAt (fun t => energyAt ε R (line d e t) (line j k t) (log L + t*dl))
      (deriv (energyAt ε R d j) (log L) * dl + velocityPair ε L R d j e k) 0 := by
  have hl : HasDerivAt (fun t => log L + t*dl) dl 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const dl).const_add (log L))
  have hv := integrated_rate (r := fun _ => R) (fun _ => hR) contDiff_const
    (show ContDiff ℝ 1 (fun t => log L + t*dl) by fun_prop)
    hl (hasDerivAt_const _ _) ε d j e k
  simp only [zero_mul,add_zero,exp_log hL] at hv
  rw [periodic_parts hd hj he hk,mul_add,← mul_assoc] at hv
  rw [(scale_rate hL hR ε d j).deriv]
  exact hv

#print axioms scaleSlope
#print axioms gradA
#print axioms gradW
#print axioms forceP
#print axioms forceM
#print axioms pairing
#print axioms velocityPair
#print axioms scale_cont
#print axioms gradA_smooth
#print axioms gradW_smooth
#print axioms pairing_cont
#print axioms periodic_parts
#print axioms scale_rate
#print axioms first_variation
end ADM.Gowdy.Cross.Canonical
