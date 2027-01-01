import OrderFamilyScalar

/-! # Exact five powers under uniform relative dilation -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

namespace Family
def leading (B : Theory) (r : R) := limitNormal B.c B.m r

def correct (B : Theory) (A : R → Op) (r : R) := tilt (exponentH B.c B.m) square (A r)

def second (B : Theory) := correct B (feedback B.a)
def third (B : Theory) := correct B (cubic B.b)
def fourth (B : Theory) := correct B (spatialChange B.a)
def sixth (B : Theory) := correct B (remnant B.d)

theorem powers (B : Theory) (t : ℝ) (r : R) :
    dressed t B.c B.a B.m B.u B.Λ r =
      leading B r + amp 2 t • second B r + amp 3 t • third B r +
        amp 4 t • fourth B r + amp 6 t • sixth B r := by
  rw [dressed,branch_eq B.model B.branch B.wave]
  simp only [tilt_add,tilt_smul,vacuum_eq B.mass,amp,character,Int.cast_ofNat,
    show (-1/3:ℝ)*2*t = -2/3*t by ring,show (-1/3:ℝ)*3*t = -t by ring,
    show (-1/3:ℝ)*4*t = -4/3*t by ring,show (-1/3:ℝ)*6*t = -2*t by ring]
  rfl

def readout (A : R → Op) (N : R) (v : E) : Output :=
  fun j z => (A (N * sigma z) (v j)).val z

variable {δ : ℕ → ℤ} {n : ℤ} {v : E}

theorem action_at (B : Theory) (N : R) (h : Projection.Eigen (sweep δ) (-1/3) n v)
    (j : ℕ) (z : Q) (t : ℝ) :
    (sweep δ t (act (B.op N) v) j).val z =
      amp n t * (dressed t B.c B.a B.m B.u B.Λ (N*sigma z) (v j)).val z := by
  have e : pre (-t) (pre t (v j)) = v j := by
    rw [←Module.End.mul_apply,←pre_flow.add,neg_add_cancel,pre_flow.unit,Module.End.one_apply]
  have k := B.frozen N (pre t (v j)) z t
  rw [conj_act,e,(sweep_iff.mp h j) t,map_smul,w_smul] at k
  rw [sweep_at,w_smul,act_at,pre_at,k,←mul_assoc,amp,←char_add,←add_assoc,neg_add_cancel,zero_add]
  rfl

#print axioms powers
#print axioms action_at
end Family
end Order

end ADM.Quantum.Response
