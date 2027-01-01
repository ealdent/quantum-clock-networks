import TorusHelixEmbedding
import TorusHelixRicci

/-! # The physical field associated with the four canonical amplitudes -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Helix
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000

variable {s c : ℝ} {u : Atlas s c} {d : State} {z : Q}
  {h a b : ℝ} {A B : Tensor R} {x y : R}

abbrev Params := ℝ × Plane × Plane
def origin (s : ℝ) : Params := (s,0,0)

def lift : Params →L[ℝ] State :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (put.prodMap put)

theorem lift_apply (y : Params) : lift y = (y.1,put y.2.1,put y.2.2) := rfl

theorem lift_origin (s : ℝ) : lift (origin s) = ((s,0,0) : State) := by
  simp only [origin,lift_apply,map_zero]

theorem near (u : Atlas s c) :
    ∀ᶠ y in 𝓝 (origin s), Ball s u.t (lift y) :=
  lift.continuous.continuousAt.eventually (by rw [lift_origin]; exact u.near)

variable {y : Params}
theorem metric0 (hd : Ball s u.t (lift y)) :
    (g (u.core (lift y))).q = screw (1-2*y.2.1.1) (1+y.2.1.1) y.2.1.2 := by
  rw [u.metric,u.X_eq hd,show (lift y).2.1 = put y.2.1 from rfl,frame_put,
    ← screw_delta,screw_add,zero_add,neg_mul,← sub_eq_add_neg]

theorem metric (hd : Ball s u.t (lift y)) :
    (g (u.z (lift y))).q = screw (Real.exp (2*y.1)*(1-2*y.2.1.1))
      (Real.exp (2*y.1)*(1+y.2.1.1)) (Real.exp (2*y.1)*y.2.1.2) := by
  change Real.exp (2*y.1) • (g (u.core (lift y))).q = _
  rw [metric0 hd,screw_scale]

theorem free_momentum (hd : Ball s u.t (lift y)) :
    u.K (lift y) = screw (-2*y.2.2.1) y.2.2.1 y.2.2.2 := by
  rw [u.K_eq hd]
  exact frame_put y.2.2

theorem charge_zero (hd : Ball s u.t (lift y)) : u.charge (lift y) = 0 := by
  have hx : Shape (u.X (lift y)) := by
    rw [u.X_eq hd,show (lift y).2.1 = put y.2.1 from rfl,frame_put]
    exact screw_shape ..
  have hp : Shape (u.K (lift y)) := ⟨_,_,_,free_momentum hd⟩
  funext j
  rw [Atlas.charge,hx.flux hp,Pi.zero_apply,map_zero]
  rfl

theorem vacuum (hd : Ball s u.t (lift y)) :
    LatticeExact.Vacuum c (u.z (lift y)) (u.W (lift y)) :=
  (u.vacuum_iff hd).mpr (charge_zero hd)

theorem metric_shape (hd : Ball s u.t (lift y)) : Shape (g (u.z (lift y))).q :=
  ⟨_,_,_,metric hd⟩

theorem curved (hd : Ball s u.t (lift y)) (hb : y.2.1.2 ≠ 0) (p : Point) :
    eval p (g (u.z (lift y))).ric < 0 :=
  scalar_neg (metric hd) (mul_ne_zero (Real.exp_pos _).ne' hb) p

#print axioms metric
#print axioms charge_zero
#print axioms curved

end ADM.Quantum.TorusAtlas.Helix
