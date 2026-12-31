import HorizontalGaugeMaterial

/-! # A horizontal normal velocity and its obstruction

The velocity 2 N K with 2 K = Lie_X q + 2 τ q uses a spatial motion
N X and a vertical compensation. On the material label its action
is advection by -N X. Even with all such vertical compensations its
bracket on this label has rank at most one at every point. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
namespace Material
open Angular
open scoped ContDiff

def derivative (X : V → V) (f : V → ℝ) : V → ℝ :=
  fun y => fderiv ℝ f y (X y)

def move (X : V → V) (N f : V → ℝ) : V → ℝ :=
  -(N * derivative X f)

/-- The spatial part of the variation, with the derivative indexed
first and the component indexed second. -/
def lie (q : Axis → Axis → V → ℝ) (X : V → V) (y : V) (i j : Axis) : ℝ :=
  derivative X (q i j) y + ∑ k,
    ((fderiv ℝ (fun z => X z k) y (Pi.single i 1)) * q k j y +
    q i k y * (fderiv ℝ (fun z => X z k) y (Pi.single j 1)))

def compensate (N : V → ℝ) (X : V → V) (y : V) (i k : Axis) : ℝ :=
  -(fderiv ℝ N y (Pi.single i 1)) * X y k

theorem compensated (q : Axis → Axis → V → ℝ) {y : V} {X : V → V} {N : V → ℝ}
    (hx : DifferentiableAt ℝ X y) (hn : DifferentiableAt ℝ N y)
    (τ : ℝ) (i j : Axis) :
    lie q (fun u => N u • X u) y i j + (2 * (τ * N y)) * q i j y +
      (∑ k, (compensate N X y i k * q k j y + q i k y * compensate N X y j k)) =
      N y * (lie q X y i j + 2 * τ * q i j y) := by
  have hk (k : Axis) : DifferentiableAt ℝ (fun z => X z k) y :=
    (ContinuousLinearMap.proj k : Cov V).differentiableAt.comp y hx
  simp only [lie,derivative,map_smul,smul_eq_mul]
  rw [mul_add (N y),mul_add (N y),Finset.mul_sum,add_right_comm,add_assoc (N y * _) (∑ _, _) (∑ _, _),
    ← Finset.sum_add_distrib]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hd : fderiv ℝ (fun u => (N u • X u) k) y =
        N y • fderiv ℝ (fun z => X z k) y + X y k • fderiv ℝ N y :=
      (hn.hasFDerivAt.mul (hk k).hasFDerivAt).fderiv
    simp only [hd,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul,compensate]
    ring
  ring

theorem commutator {y : V} {X : V → V} {N M f : V → ℝ}
    (hn : DifferentiableAt ℝ N y) (hm : DifferentiableAt ℝ M y)
    (hf : DifferentiableAt ℝ (derivative X f) y) :
    move X N (move X M f) y - move X M (move X N f) y =
      (N y * derivative X M y - M y * derivative X N y) * derivative X f y := by
  have hd (g : V → ℝ) (hg : DifferentiableAt ℝ g y) :
      derivative X (move X g f) y =
        -(g y * derivative X (derivative X f) y + derivative X f y * derivative X g y) := by
    change fderiv ℝ (-(g * derivative X f)) y (X y) = _
    rw [(hg.hasFDerivAt.mul hf.hasFDerivAt).neg.fderiv]
    rfl
  change -(N y * derivative X (move X M f) y) -
    -(M y * derivative X (move X N f) y) = _
  rw [hd _ hn,hd _ hm]
  ring

def periodic (f : V → ℝ) : Prop :=
  ∀ (y : V) (i : Axis), f (y + Pi.single i (2*Real.pi)) = f y

def lapse (l : Cov V) (y x : V) : ℝ := l (fun i => Real.sin (x i - y i))

theorem lapse_periodic (l : Cov V) (y : V) : periodic (lapse l y) := by
  intro x i
  apply congrArg l
  funext j
  by_cases hij : j = i
  · subst j
    simp only [Pi.add_apply,Pi.single_eq_same]
    rw [add_sub_right_comm,Real.sin_add_two_pi]
  simp [hij]

theorem lapse_derivative (l : Cov V) (y : V) : HasFDerivAt (lapse l y) l y := by
  have ht : HasFDerivAt (fun x : V => fun i => Real.sin (x i - y i))
      (ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj i : Cov V)) y := by
    apply hasFDerivAt_pi.mpr
    intro i
    simpa only [sub_self,Real.cos_zero,one_smul] using
      (((hasFDerivAt_apply (𝕜:=ℝ) i y).sub_const (y i)).sin)
  exact l.hasFDerivAt.comp y ht

private theorem transverse (v : V) : ∃ l : Cov V, l ≠ 0 ∧ l v = 0 := by
  let p : Axis → Cov V := fun i => ContinuousLinearMap.proj i
  by_cases h : v 0 = 0
  · refine ⟨p 0,?_,h⟩
    intro e
    have he := DFunLike.congr_fun e (1:V)
    exact one_ne_zero (α:=ℝ) he
  refine ⟨v 0 • p 1 - v 1 • p 0,?_,sub_eq_zero.mpr (mul_comm _ _)⟩
  intro e
  have he := DFunLike.congr_fun e ![(0:ℝ),1,0]
  exact h (by simpa [p] using he)

/-- There is an explicit periodic smooth lapse with zero advection
commutator and nonzero prescribed metric response, for either sign
convention and every positive inverse metric. -/
theorem mismatch (X : V → V) {y : V} (hx : DifferentiableAt ℝ X y)
    {b : Cov V →L[ℝ] V} (hb : ∀ l : Cov V, l ≠ 0 → 0 < l (b l)) :
    ∃ f : V → ℝ, periodic f ∧ ContDiff ℝ ∞ f ∧
      move X 1 (move X f f) y - move X f (move X 1 f) y = 0 ∧
      rate b (fderiv ℝ f y) < 0 := by
  obtain ⟨l,hl,hlx⟩ := transverse (X y)
  let f := lapse l y
  have hc : ContDiff ℝ ∞ f := by unfold f lapse; fun_prop
  have hd : fderiv ℝ f y = l := (lapse_derivative _ _).fderiv
  refine ⟨f,lapse_periodic _ _,hc,?_,by rw [hd]; exact neg_neg_of_pos (hb l hl)⟩
  have hu : DifferentiableAt ℝ (derivative X f) y :=
    (((contDiff_infty.mp hc 2).contDiffAt.fderiv_right (m:=1) (by exact le_rfl)).differentiableAt le_rfl).clm_apply hx
  rw [commutator (N:=1) (by fun_prop) (hc.differentiable (by simp) _) hu]
  simp [derivative,hd,hlx]

#print axioms compensated
#print axioms commutator
#print axioms lapse_derivative
#print axioms mismatch
end Material
end ADM.MovingGauge.Horizontal
