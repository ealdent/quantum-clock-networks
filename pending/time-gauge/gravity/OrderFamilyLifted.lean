import OrderFamilySectors

/-! # Partial waves with two distinct leading frequencies -/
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

structure Lifted (B : Theory) where
  f : ℕ → E
  g : ℕ → E
  base : Series (ground B) (constantWave seed) f
  tick : Series (excited B) (insertion 1) g

theorem inhabited_lift (B : Theory) : Nonempty (Lifted B) := by
  obtain ⟨⟨f,h⟩,⟨g,k⟩⟩ := both B
  exact ⟨⟨f,g,h,k⟩⟩

namespace Lifted

variable (P : Lifted B) {z : Q}

def low (i : ℕ) (z : Q) := (P.f i 0).val z

def high (i : ℕ) (z : Q) := Mellin.readPower (excited B).α z (P.g i)

theorem low_limit (i : ℕ) (z : Q) :
    Tendsto (fun t => P.low i (path z t)) atTop (𝓝 1) := by
  have e := P.base.read (ground_pure B seed_joint).block (vacuumRead B z) i
  have b : (vacuumRead B z).value (constantWave seed) = 1 := seed_apply z
  rw [b] at e
  exact e.congr' (Eventually.of_forall (vacuum_at B _ z))

theorem high_limit (i : ℕ) (hz : ShapeTime.Regular z) :
    Tendsto (fun t => rotate B t * P.high i (path z t)) atTop
      (𝓝 (Mellin.value B.m (rateH B.c) z)) := by
  have e := P.tick.read (excited_pure B 1).block (clockRead B hz) i
  have b : (clockRead B hz).value (insertion 1) = Mellin.value B.m (rateH B.c) z :=
    Mellin.readPower_insertion _ _ _
  rw [b] at e
  exact e.congr' (Eventually.of_forall (clock_at B hz (P.tick.solves i).terms.small.mem))

theorem unique (T : Lifted B) (i : ℕ) (hz : ShapeTime.Regular z) :
    P.f i 0 = T.f i 0 ∧ P.high i z = T.high i z := by
  constructor
  · have k := P.base.unique T.base (by rw [sub_self]; exact (ground B).null.zero_mem) i
    simpa only [ground_null_iff,Pi.sub_apply,sub_eq_zero] using k
  · have k := P.tick.unique T.tick (by rw [sub_self]; exact (excited B).null.zero_mem) i
    exact (clockRead B hz).equal (P.tick.solves i).terms.small.mem
      (T.tick.solves i).terms.small.mem k

#print axioms low_limit
#print axioms high_limit
#print axioms unique
end Lifted
end Family
end Order

end ADM.Quantum.Response
