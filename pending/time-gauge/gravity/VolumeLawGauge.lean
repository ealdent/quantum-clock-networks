import VolumeLawBoost

/-! # The boosts as smooth torus gauge transformations
Following PeriodicSpace, use the covering space and commute with all
three generators of the period lattice. The path from the identity is
jointly smooth even at its endpoints. -/

noncomputable section
namespace ADM.VolumeLaw
open Real Set TorusSpace
open scoped ContDiff
set_option maxHeartbeats 1000000

def angle (u a x : ℝ) := a + boost u (x-a)

def jac (u a x : ℝ) := (1-u^2) / den u (cos (x-a))

theorem angle_deriv {u : ℝ} (hu : |u| < 1) (a x : ℝ) :
    HasDerivAt (angle u a) (jac u a x) x := by
  have k := (boost_deriv hu (x-a)).comp x ((hasDerivAt_id' x).sub_const a)
  simpa only [Function.comp_def,mul_one] using k.const_add a

theorem jac_pos {u : ℝ} (hu : |u| < 1) (a x : ℝ) : 0 < jac u a x :=
  boost_deriv_pos hu _

theorem jac_smooth {u : ℝ} (hu : |u| < 1) (a : ℝ) : ContDiff ℝ ∞ (jac u a) :=
  contDiff_const.div
    (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const).cos))
    (fun _ => (den_pos hu _).ne')

theorem angle_period (u a x : ℝ) : angle u a (x+2*π) = angle u a x + 2*π := by
  rw [angle,angle,add_sub_right_comm,boost_period,add_assoc]

theorem angle_inverse {u : ℝ} (hu : |u| < 1) (a x : ℝ) :
    angle (-u) a (angle u a x) = x := by
  rw [angle,angle,add_sub_cancel_left,boost_inverse hu,add_sub_cancel]

theorem angle_smooth {u : ℝ} (hu : |u| < 1) (a : ℝ) : ContDiff ℝ ∞ (angle u a) :=
  contDiff_const.add ((boost_smooth hu).comp (contDiff_id.sub contDiff_const))

def move (u a : ℝ) (x : Point) : Point :=
  fun i => if i = 0 then angle u a (x 0) else x i

@[simp] theorem move_first (u a : ℝ) (x : Point) : move u a x 0 = angle u a (x 0) := if_pos rfl

theorem move_zero (a : ℝ) (x : Point) : move 0 a x = x := by
  ext i
  by_cases hi : i = 0 <;> simp [move,hi,angle,boost_zero]

theorem move_period (u a : ℝ) (i : Fin 3) (x : Point) :
    move u a (x + (2*π) • axis i) = move u a x + (2*π) • axis i := by
  ext j
  by_cases hj : j = 0
  · subst j
    by_cases hi : i = 0 <;> simp [axis,hi,angle_period]
  · simp [move,hj]

theorem move_inverse {u : ℝ} (hu : |u| < 1) (a : ℝ) (x : Point) :
    move (-u) a (move u a x) = x := by
  ext i
  by_cases hi : i = 0 <;> simp [move,hi,angle_inverse hu]

theorem move_smooth {u : ℝ} (hu : |u| < 1) (a : ℝ) : ContDiff ℝ ∞ (move u a) := by
  rw [contDiff_pi]
  intro i
  by_cases hi : i = 0
  · subst i
    exact (angle_smooth hu a).comp (contDiff_apply ℝ ℝ 0)
  · simp only [move,if_neg hi]
    exact contDiff_apply ℝ ℝ i

theorem along_valid {u : ℝ} (hu : |u| < 1) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    |r*u| < 1 := by
  rw [abs_mul,abs_of_nonneg hr.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans_lt hu

theorem isotopy {u : ℝ} (hu : |u| < 1) (a : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Point => move (p.1*u) a p.2) (Icc 0 1 ×ˢ univ) := by
  let s : Set (ℝ × Point) := Icc 0 1 ×ˢ univ
  have h : ContDiffOn ℝ ∞ (fun p : ℝ × Point => p.1*u) s :=
    (contDiff_fst.mul contDiff_const).contDiffOn
  have k (i : Fin 3) : ContDiffOn ℝ ∞ (fun p : ℝ × Point => p.2 i) s :=
    ((contDiff_apply ℝ ℝ i).comp contDiff_snd).contDiffOn
  have e := (k 0).sub (contDiffOn_const (c:=a))
  have ht : ContDiffOn ℝ ∞ (fun p : ℝ × Point => tilt (p.1*u) (p.2 0-a)) s :=
    (h.mul e.sin).div (contDiffOn_const.add (h.mul e.cos)) fun p hp =>
      (lower_pos (along_valid hu hp.1) _).ne'
  rw [contDiffOn_pi]
  intro i
  by_cases hi : i = 0
  · subst i
    exact contDiffOn_const.add (e.sub (contDiffOn_const.mul (contDiff_arctan.comp_contDiffOn ht)))
  · simp only [move,if_neg hi]
    exact k i

def pull {u : ℝ} (hu : |u| < 1) (a : ℝ) : R →ₗ[ℝ] R where
  toFun f := ⟨fun x => eval (move u a x) f,(smooth f).comp (move_smooth hu a),by
    intro i x
    dsimp only
    rw [move_period]
    exact periodic f i _⟩
  map_add' f g := by apply eval_ext; intro x; exact map_add (eval _) f g
  map_smul' r f := by apply eval_ext; intro x; exact map_smul (eval _) r f

theorem pull_eval {u : ℝ} (hu : |u| < 1) (a : ℝ) (f : R) (x : Point) :
    eval x (pull hu a f) = eval (move u a x) f := rfl

theorem pull_mul {u : ℝ} (hu : |u| < 1) (a : ℝ) (f g : R) :
    pull hu a (f*g) = pull hu a f * pull hu a g := by
  apply eval_ext
  intro x
  rw [map_mul (eval x),pull_eval,pull_eval,pull_eval,map_mul]

theorem pull_one {u : ℝ} (hu : |u| < 1) (a : ℝ) : pull hu a 1 = 1 := by
  apply eval_ext
  intro x
  rw [pull_eval,map_one,map_one]

theorem neg_valid {u : ℝ} (hu : |u| < 1) : |-u| < 1 := by rwa [abs_neg]

theorem pull_inverse {u : ℝ} (hu : |u| < 1) (a : ℝ) (f : R) :
    pull hu a (pull (neg_valid hu) a f) = f := by
  apply eval_ext
  intro x
  rw [pull_eval,pull_eval,move_inverse hu]

#print axioms angle_deriv
#print axioms move_smooth
#print axioms move_period
#print axioms move_inverse
#print axioms isotopy
#print axioms pull_inverse
end ADM.VolumeLaw
