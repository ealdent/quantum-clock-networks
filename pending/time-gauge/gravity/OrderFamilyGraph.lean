import OrderFamilyOscillation
import MomentGraph

/-! # Returning both corrected sectors to the original ADM wave space -/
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
variable {B : Theory} {S : Sector B} {n k l : ℤ} {p q : E}

namespace Lifted

variable (P : Lifted B) (i : ℕ) (b d : ℂ) {z : Q}

def factor (B : Theory) (z : Q) := Complex.exp ((Taylor.phase B.c B.a B.m).value z)

theorem factor_ne (B : Theory) (z : Q) : factor B z ≠ 0 := Complex.exp_ne_zero _

theorem factor_norm (B : Theory) (z : Q) (t : ℝ) : ‖factor B (path z t)‖ = ‖factor B z‖ := by
  simp [factor,Taylor.phase,Complex.norm_exp,scaled_square]

/-- A single sequence for each fixed accuracy i, before choosing the tests. -/
def trial (j : ℕ) : Wave :=
  b • Taylor.cutoff (Taylor.phase B.c B.a B.m) (P.f i 0) j +
  d • Mellin.polynomialWave B.c B.a B.m (excited B).α (P.g i) j j

def envelope (xs : List Op) (z : Q) : ℂ :=
  b * (Taylor.run frameOf[B] xs (P.f i 0)).val z +
  d * Mellin.readPower (excited B).α z (act (Taylor.run frameOf[B] xs) (P.g i))

def answer (xs : List Op) (z : Q) := factor B z * P.envelope i b d xs z

theorem trial_spatial (X : Vec R) (j : ℕ) : D X (P.trial i b d j) = 0 := by
  have e : act (D X) (P.g i) = 0 := funext fun l => (P.tick.solves i).terms.symmetry l X
  have k : D X (Mellin.sumWave (Mellin.approximants (excited B).α j) (P.g i)) = 0 := by
    rw [Mellin.sumWave_act,e]
    simp only [Mellin.sumWave,Pi.zero_apply,smul_zero,Finsupp.sum,Finset.sum_const_zero]
  rw [trial,map_add,map_smul,map_smul,Mellin.polynomialWave,
    Mellin.spatial_cutoff _ _ _ X _ ((P.base.solves i).terms.symmetry 0 X),
    Mellin.spatial_cutoff _ _ _ X _ k,smul_zero,smul_zero,add_zero]

theorem trial_graph {xs : List Op} (h : Mellin.ADMword xs) (hz : ShapeTime.Regular z) :
    Tendsto (fun j => (Taylor.run id xs (P.trial i b d j)).val z) atTop
      (𝓝 (P.answer i b d xs z)) := by
  have u := Taylor.all_words B.c B.a B.m xs h.twice (P.f i 0) z
  have v := Mellin.graph_diagonal B.c B.a B.m (excited B).α h (p := P.g i)
    (P.tick.solves i).terms.small.mem hz
  simp only [trial,map_add,map_smul,w_add,w_smul]
  convert (u.const_mul b).add (v.const_mul d) using 2
  unfold answer envelope factor Mellin.wordValue
  ring

theorem empty (z : Q) : P.envelope i b d [] z = b * P.low i z + d * P.high i z := rfl

#print axioms factor_norm
#print axioms trial_spatial
#print axioms trial_graph

end Lifted
end Family
end Order

end ADM.Quantum.Response
