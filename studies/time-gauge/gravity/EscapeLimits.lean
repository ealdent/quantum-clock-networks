import EscapePotential
import WeightConstraint

/-! # A domain with finite limits on expanding flat tori

Only the weight-zero labels can contribute nonzero values at infinity.
The construction uses the actual metric path, with no assigned action
of dilations on the completed wave space.
-/
noncomputable section
namespace ADM.Quantum.Escape
open TorusSpace Wheeler HJ Weight Filter
open scoped Topology
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000

inductive Allowed (B : Set ℝ) : L → Prop
  | negative {a : L} {d : ℝ} (e : Eigen a d) (hd : d < 0) : Allowed B a
  | level {a : L} (e : Eigen a 0) (h : Level B a) : Allowed B a
  | shape {a : L} (e : Eigen a (1/2)) (h : Shape B a) : Allowed B a
  | critical {a : L} (e : Eigen a (3/2)) (h : Critical B a) : Allowed B a

def path (c s : ℝ) := rescale s (base c)

theorem path_metric (c s : ℝ) : (g (path c s)).q = Real.exp s • delta := rfl
theorem path_scalar (c s : ℝ) : phi (path c s) = constR R c := rfl

def assignment (c : ℝ) (a : L) : ℝ :=
  limUnder atTop (fun s => region.calculus.value (path c s) a)

variable {a : L} {B : Set ℝ} {c d : ℝ}

theorem path_weight (e : Eigen a d) (c s : ℝ) :
    region.calculus.value (path c s) a = Real.exp (d*s) * region.calculus.value (base c) a :=
  finite_weight s (base c) e

theorem volume_blowup (c : ℝ) :
    Tendsto (fun s => region.calculus.value (path c s) metric.v) atTop atTop := by
  have e := volume_eigen 1
  rw [smeared_one] at e
  simp_rw [path_weight e]
  exact (Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show (0:ℝ) < 3/2 by norm_num))).atTop_mul_const
    (volume_positive (base c))

theorem negative_limit (e : Eigen a d) (hd : d < 0) (c : ℝ) :
    Tendsto (fun s => region.calculus.value (path c s) a) atTop (𝓝 0) := by
  simp_rw [path_weight e]
  simpa only [zero_mul] using (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg hd)).mul_const (region.calculus.value (base c) a)

theorem level_limit (e : Eigen a 0) (c : ℝ) :
    Tendsto (fun s => region.calculus.value (path c s) a) atTop
      (𝓝 (region.calculus.value (base c) a)) := by
  simp_rw [path_weight e,zero_mul,Real.exp_zero,one_mul]
  exact tendsto_const_nhds

theorem shape_limit (hc : c ∈ B) (e : Eigen a (1/2)) (h : Shape B a) :
    Tendsto (fun s => region.calculus.value (path c s) a) atTop (𝓝 0) := by
  obtain ⟨N,h⟩ := h
  simp_rw [path_weight e,h c hc (base c) rfl,U_base,mul_zero]
  exact tendsto_const_nhds

theorem quiet_limit (hc : c ∈ B) (h : Quiet B a) :
    Tendsto (fun s => region.calculus.value (path c s) a) atTop (𝓝 0) := by
  simp_rw [h c hc _ (path_scalar c _)]
  exact tendsto_const_nhds

theorem label_limit (hc : c ∈ B) (ha : Allowed B a) :
    Tendsto (fun s => region.calculus.value (path c s) a) atTop (𝓝 (assignment c a)) := by
  unfold assignment
  cases ha with
  | negative e hd =>
    rw [(negative_limit e hd c).limUnder_eq]
    exact negative_limit e hd c
  | level e _ =>
    rw [(level_limit e c).limUnder_eq]
    exact level_limit e c
  | shape e h =>
    rw [(shape_limit hc e h).limUnder_eq]
    exact shape_limit hc e h
  | critical e h =>
    rw [(quiet_limit hc (h.quiet e)).limUnder_eq]
    exact quiet_limit hc (h.quiet e)

theorem kill_neg (B : Set ℝ) (c : ℝ) (e : Eigen a d) (hd : d < 0) :
    Killed (Allowed B) (assignment c) a :=
  ⟨.negative e hd,(negative_limit e hd c).limUnder_eq⟩

theorem kill_level (hc : c ∈ B) (e : Eigen a 0) (h : Quiet B a) :
    Killed (Allowed B) (assignment c) a :=
  ⟨.level e h.level,(quiet_limit hc h).limUnder_eq⟩

theorem kill_shape (hc : c ∈ B) (e : Eigen a (1/2)) (h : Shape B a) :
    Killed (Allowed B) (assignment c) a :=
  ⟨.shape e h,(shape_limit hc e h).limUnder_eq⟩

theorem kill_top (hc : c ∈ B) (e : Eigen a (3/2)) (h : Critical B a) :
    Killed (Allowed B) (assignment c) a :=
  ⟨.critical e h,(quiet_limit hc (h.quiet e)).limUnder_eq⟩

theorem kill_zero (B : Set ℝ) (c : ℝ) : Killed (Allowed B) (assignment c) 0 :=
  kill_neg B c (d := -1) (by simp [Eigen]) (by norm_num)

theorem kill_U (hc : c ∈ B) (N : R) : Killed (Allowed B) (assignment c) (U N) :=
  kill_shape hc (scale_curvature N) ⟨N,fun _ _ _ _ => rfl⟩

theorem kill_inverse (B : Set ℝ) (c : ℝ) : Killed (Allowed B) (assignment c) metric.w :=
  kill_neg B c inverse_eigen (by norm_num)

theorem scalar_allowed (B : Set ℝ) : Allowed B scalar :=
  .level scalar_eigen (scalar_level B)

theorem assignment_scalar (c : ℝ) : assignment c scalar = c :=
  (level_limit scalar_eigen c).limUnder_eq.trans (scalar_value c)

#print axioms path_weight
#print axioms volume_blowup
#print axioms label_limit
#print axioms kill_U
#print axioms kill_inverse
#print axioms assignment_scalar
end ADM.Quantum.Escape
