import ModularTime.AreaHierarchy

/-!
Smooth WKB jets in u = 1/(kt). The analytic input is an exact smooth,
normalized local frequency satisfying the phase equation. Only the germ at
zero matters. The paper identifies this germ using the Hankel solution.
-/
noncomputable section
namespace ModularTime.Gowdy.WKB
open Real Filter Set
open scoped Topology ContDiff
set_option maxHeartbeats 800000

abbrev Fn := ℝ → ℝ
abbrev Smooth (f : Fn) := ContDiffAt ℝ ∞ f 0
def Euler (f : Fn) (u : ℝ) := u * deriv f u
def J (f : Fn) (u : ℝ) := Euler f u / f u
def K (f : Fn) (u : ℝ) := -(Euler (J f) u + J f u)/2 + (J f u)^2/4
def rad (f : Fn) (u : ℝ) := 1 + u^2/4 + u^2*K f u
def step (f : Fn) (u : ℝ) := √(rad f u)
def shear (f : Fn) (u : ℝ) := u * J f u / 2

structure Good (f : Fn) : Prop where
  smooth : Smooth f
  unit : f 0 = 1

structure Exact (f : Fn) : Prop extends Good f where
  law : ∀ᶠ u in 𝓝 (0:ℝ), (f u)^2 = rad f u

/-- f equals g plus u^d times a smooth remainder with value C at zero. -/
def Leading (f g : Fn) (d : ℕ) (C : ℝ) : Prop :=
  ∃ a : Fn, Smooth a ∧ a 0 = C ∧ ∀ᶠ u in 𝓝 (0:ℝ), f u - g u = u^d * a u

variable {f g a : Fn} {d : ℕ} {C : ℝ}

theorem diff_near (hf : Smooth f) : ∀ᶠ u in 𝓝 (0:ℝ), DifferentiableAt ℝ f u :=
  ((hf.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
    (fun _ h => h.differentiableAt_one)

theorem smooth_Euler (hf : Smooth f) : Smooth (Euler f) :=
  contDiffAt_id.mul (show Smooth (deriv f) from
    (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const)

theorem Good.pos (hf : Good f) : ∀ᶠ u in 𝓝 (0:ℝ), 0 < f u :=
  hf.smooth.continuousAt.eventually (lt_mem_nhds (by rw [hf.unit]; norm_num))

theorem Good.smooth_J (hf : Good f) : Smooth (J f) :=
  (smooth_Euler hf.smooth).div hf.smooth (by rw [hf.unit]; norm_num)

theorem Good.smooth_K (hf : Good f) : Smooth (K f) := by
  have hj := hf.smooth_J
  have he := smooth_Euler hj
  unfold Smooth K
  fun_prop

theorem Good.smooth_rad (hf : Good f) : Smooth (rad f) := by
  have hk := hf.smooth_K
  unfold Smooth rad
  fun_prop

theorem Good.next (hf : Good f) : Good (step f) :=
  ⟨hf.smooth_rad.sqrt (by simp [rad]),by simp [step,rad]⟩

theorem Good.step_sq (hf : Good f) : ∀ᶠ u in 𝓝 (0:ℝ), (step f u)^2 = rad f u := by
  filter_upwards [hf.smooth_rad.continuousAt.eventually
    (lt_mem_nhds (show 0 < rad f 0 by simp [rad]))] with u hu
  exact Real.sq_sqrt hu.le

theorem leading_Euler (hf : Smooth f) (hg : Smooth g) (hd : 0 < d)
    (ha : Smooth a) (he : ∀ᶠ u in 𝓝 (0:ℝ), f u - g u = u^d*a u) :
    ∀ᶠ u in 𝓝 (0:ℝ), Euler f u - Euler g u = u^d*(d*a u+Euler a u) := by
  have heq : (fun u => f u-g u) =ᶠ[𝓝 (0:ℝ)] (fun u => u^d*a u) := he
  filter_upwards [heq.deriv,diff_near hf,diff_near hg,diff_near ha] with u hu h1 h2 h3
  have hder : deriv f u-deriv g u = d*u^(d-1)*a u+u^d*deriv a u := by
    exact (h1.hasDerivAt.sub h2.hasDerivAt).deriv.symm.trans
      (hu.trans ((hasDerivAt_pow d u).mul h3.hasDerivAt).deriv)
  have hpow : u^(d-1)*u=u^d := by rw [← pow_succ,Nat.sub_add_cancel hd]
  unfold Euler
  linear_combination u*hder + (d:ℝ)*a u*hpow

theorem leading_J (hf : Good f) (hg : Good g) (hd : 0 < d) (he : Leading f g d C) :
    Leading (J f) (J g) d (d*C) := by
  obtain ⟨a,ha,ha0,he⟩ := he
  let b (u : ℝ) := (d*a u + Euler a u - J g u*a u)/f u
  have hb : Smooth b := by
    exact (((contDiffAt_const.mul ha).add (smooth_Euler ha)).sub
      (hg.smooth_J.mul ha)).div hf.smooth (by rw [hf.unit]; norm_num)
  refine ⟨b,hb,by simp [b,Euler,J,ha0,hf.unit],?_⟩
  filter_upwards [hf.pos,hg.pos,he,leading_Euler hf.smooth hg.smooth hd ha he]
    with u h1 h2 h3 h4
  unfold b J
  field_simp
  linear_combination g u*h4 - Euler g u*h3

theorem leading_K (hf : Good f) (hg : Good g) (hd : 0 < d) (he : Leading f g d C) :
    Leading (K f) (K g) d (-((d:ℝ)+1)*d*C/2) := by
  obtain ⟨a,ha,ha0,he⟩ := leading_J hf hg hd he
  let b (u : ℝ) := -((d+1:ℝ)*a u+Euler a u)/2+a u*(J f u+J g u)/4
  have hb : Smooth b := by
    exact (((contDiffAt_const.mul ha).add (smooth_Euler ha)).neg.div_const _).add
      ((ha.mul (hf.smooth_J.add hg.smooth_J)).div_const _)
  refine ⟨b,hb,by simp [b,Euler,J,ha0];ring,?_⟩
  filter_upwards [he,leading_Euler hf.smooth_J hg.smooth_J hd ha he] with u h3 h4
  unfold b K
  linear_combination (-1/2)*h4 + ((J f u+J g u)/4-1/2)*h3

theorem advance_to {G : Fn} (hf : Good f) (hg : Good g) (hG : Good G)
    (law : ∀ᶠ u in 𝓝 (0:ℝ), (G u)^2 = rad g u)
    (hd : 0 < d) (he : Leading f g d C) :
    Leading (step f) G (d+2) (-((d:ℝ)+1)*d*C/4) := by
  obtain ⟨a,ha,ha0,he⟩ := leading_K hf hg hd he
  let b (u : ℝ) := a u / (step f u + G u)
  have hb : Smooth b := ha.div (hf.next.smooth.add hG.smooth)
    (by rw [hf.next.unit,hG.unit];norm_num)
  refine ⟨b,hb,by unfold b; rw [ha0,hf.next.unit,hG.unit]; ring,?_⟩
  filter_upwards [hf.next.pos,hG.pos,hf.step_sq,law,he] with u h1 h2 h3 h4 h5
  unfold b
  rw [← mul_div_assoc,eq_div_iff (by positivity),pow_add]
  unfold rad at h3 h4
  linear_combination h3-h4 + u^2*h5

theorem advance (hf : Good f) (hg : Exact g) (hd : 0 < d) (he : Leading f g d C) :
    Leading (step f) g (d+2) (-((d:ℝ)+1)*d*C/4) :=
  advance_to hf hg.toGood hg.toGood hg.law hd he

end ModularTime.Gowdy.WKB
