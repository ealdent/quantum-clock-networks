import TorusHomogeneousProper
import ADMSylvester

/-! # A smooth Lorentzian line element with the homogeneous proper-time calibration -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open TensorForm (Index)
open LatticeLift LatticeReduced
open LatticeAtlas (Free Sequence coefficient site)
open TorusModuli (Hom Input)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c : ℝ} {u : Atlas s c} {d : State}

open scoped Matrix
open TorusMetric
abbrev Tangent := ℝ × Point

/-- The spatial projection in ADM coordinates. -/
def spatial (b : Gauge u) (d : State) (x : Point) : Tangent →ₗ[ℝ] Point :=
  (LinearMap.snd ℝ ℝ Point) + (LinearMap.fst ℝ ℝ Point).smulRight
    (fun i => eval x (b.shift d i))

/-- The spacetime metric on tangents to the covering coordinates, with
signature (-,+,+,+). The fields on the cover are periodic. -/
def line (b : Gauge u) (d : State) (x : Point) : Tangent →ₗ[ℝ] Tangent →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w : Tangent =>
    -(eval x (b.N d))^2 * v.1 * w.1 +
      spatial b d x v ⬝ᵥ (atPoint (u.q d) x *ᵥ spatial b d x w))
    (by intros; simp only [Prod.fst_add,map_add,add_dotProduct]; ring)
    (by intros; simp only [Prod.smul_fst,map_smul,smul_dotProduct,smul_eq_mul]; ring)
    (by intros; simp only [Prod.fst_add,map_add,Matrix.mulVec_add,dotProduct_add]; ring)
    (by intros; simp only [Prod.smul_fst,map_smul,Matrix.mulVec_smul,dotProduct_smul,
      smul_eq_mul]; ring)

theorem line_eq (b : Gauge u) (d : State) (x : Point) (v w : Tangent) :
    line b d x v w = -(eval x (b.N d))^2 * v.1 * w.1 +
      spatial b d x v ⬝ᵥ (atPoint (u.q d) x *ᵥ spatial b d x w) := rfl

theorem spatial_eq (b : Gauge u) (d : State) (x : Point) (v : Tangent) :
    spatial b d x v = v.2 + v.1 • (fun i => eval x (b.shift d i)) := rfl

theorem symmetric (b : Gauge u) (d : State) (x : Point) (v w : Tangent) :
    line b d x v w = line b d x w v := by
  have hq : (atPoint (u.q d) x)ᵀ = atPoint (u.q d) x := by
    ext i j
    exact congrArg (eval x) ((g (u.z d)).sq j i)
  rw [line_eq,line_eq,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,
    hq,dotProduct_comm,mul_right_comm]

theorem spacelike (b : Gauge u) (d : State) (x : Point) {w : Point} (hw : w ≠ 0) :
    0 < line b d x (0,w) (0,w) := by
  have ht := (positive_definite (u.z d) x).2 w hw
  rw [star_trivial] at ht
  simp only [line_eq,spatial_eq,zero_smul,add_zero,mul_zero,zero_add]
  exact ht

theorem line_smooth {b : Gauge u} {γ : ℝ → State} {t : ℝ}
    (h : RegularAt b γ t) (v w : Tangent) (x : Point) :
    ContDiffAt ℝ ∞ (fun y : ℝ × Point => line b (γ y.1) y.2 v w) (t,x) := by
  have hs (v : Tangent) (i : I) : ContDiffAt ℝ ∞ (fun y : ℝ × Point =>
      spatial b (γ y.1) y.2 v i) (t,x) :=
    contDiffAt_const.add (contDiffAt_const.mul (h.shift i x))
  simp only [line_eq,Matrix.mulVec,dotProduct,atPoint,Matrix.of_apply]
  refine ContDiffAt.add ?_ (ContDiffAt.sum fun i _ => (hs v i).mul ?_)
  · exact (((h.lapse x).pow 2).neg.mul contDiffAt_const).mul contDiffAt_const
  · exact ContDiffAt.sum fun j _ => (h.metric i j x).mul (hs w j)

theorem line_periodic (b : Gauge u) (d : State) (i : I) (x : Point) :
    line b d (x + (2*Real.pi) • axis i) = line b d x := by
  have hs (v : Tangent) : spatial b d (x + (2*Real.pi) • axis i) v = spatial b d x v := by
    funext j
    simp only [spatial_eq,Pi.add_apply,Pi.smul_apply,periodic _ i x]
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  simp only [line_eq,hs,Matrix.mulVec,dotProduct,atPoint,Matrix.of_apply,periodic _ i x]

#print axioms symmetric
#print axioms spacelike
#print axioms line_smooth
#print axioms line_periodic


/-- Normal with unit coordinate-time component. -/
def axisTime (b : Gauge u) (d : State) (x : Point) : Tangent :=
  (1, -(fun i => eval x (b.shift d i)))

theorem normal_pair (b : Gauge u) (d : State) (x : Point) (v : Tangent) :
    line b d x v (axisTime b d x) = -(eval x (b.N d))^2 * v.1 := by
  simp [line_eq,spatial_eq,axisTime]

theorem timelike (b : Gauge u) (d : State) (x : Point) :
    line b d x (axisTime b d x) (axisTime b d x) < 0 := by
  rw [normal_pair,axisTime,mul_one]
  exact neg_neg_of_pos (sq_pos_of_ne_zero (right_ne_zero_of_mul (b.oriented d x).ne))

theorem nondegenerate (b : Gauge u) (d : State) (x : Point) (v : Tangent)
    (h : ∀ w, line b d x v w = 0) : v = 0 := by
  obtain ⟨r,y⟩ := v
  have hr := h (axisTime b d x)
  rw [normal_pair] at hr
  have hn : -(eval x (b.N d))^2 ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero _ (right_ne_zero_of_mul (b.oriented d x).ne))
  have hz : r = 0 := (mul_eq_zero.mp hr).resolve_left hn
  subst r
  have he : y = 0 := by
    by_contra hy
    exact (spacelike b d x hy).ne' (h (0,y))
  rw [he]
  rfl

theorem Pure.axisTime_eq (hp : Pure d) (hd : Ball s u.t d) (b : Gauge u) (x : Point) :
    axisTime b d x = (1,0) := by
  have hz : (fun i => eval x (b.shift d i)) = (0:Point) := by
    funext i
    rw [(hp.gauge hd b).2,Pi.zero_apply,map_zero,Pi.zero_apply]
  rw [axisTime,hz,neg_zero]

/-- The rate of the integrated proper time is exactly the metric norm
of the future coordinate tangent (time orientation by increasing scale). -/
theorem Trajectory.proper_line {ε t : ℝ} {γ : ℝ → State} (h : Trajectory u d ε γ)
    (b : Gauge u) (ht : t ∈ Ioo (-ε) ε) (x : Point) :
    line b (γ t) x (1,0) (1,0) = -(deriv (proper b γ) t)^2 := by
  have he := (h.pure _ ht).axisTime_eq (h.inside t ht) b x
  have he' := (h.pure _ ht).gauge (h.inside t ht) b
  have hN : eval x (b.N (γ t)) = eval 0 (b.N (γ t)) := by
    rw [he'.1,map_smul,map_smul,map_one,map_one]
  rw [← he,normal_pair,axisTime,mul_one,(h.proper_deriv b ht).deriv,sq_abs,hN]

#print axioms normal_pair
#print axioms timelike
#print axioms nondegenerate
#print axioms Trajectory.proper_line

end ADM.Quantum.TorusAtlas.Homogeneous
