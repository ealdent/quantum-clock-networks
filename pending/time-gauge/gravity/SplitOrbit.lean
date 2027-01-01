import SplitCompile

/-! # Separation of the two gradient radii and the shifted metric -/
noncomputable section
namespace ADM.Split
open SplitLimit SplitWick Finset
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {n : ℕ} {x y z : Site n}

def Close (x y : Site n) : Prop :=
  ∃ k : ℤ, -2 ≤ k ∧ k ≤ 2 ∧ y 0 = x 0 + k

def Far (x y : Site n) : Prop :=
  ∃ k : ℤ, 7 ≤ k ∧ k ≤ 9 ∧ y 0 = x 0 + k

def RingAt (r : ℕ) (x y : Site n) : Prop :=
  ∃ u : Offset, y = x + rot n u ∧ ∀ i, u i = -(r:ℤ) ∨ u i = 0 ∨ u i = (r:ℤ)

theorem close_self (x : Site n) : Close x x := ⟨0,by decide,by decide,by simp⟩

theorem mod_small (hn : 20 ≤ n) {k m : ℤ} (he : (k : ZMod (n+1)) = m)
    (hl : -20 ≤ k-m) (hu : k-m ≤ 20) : k = m := by
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (k-m) (n+1)).mp
    (by rw [Int.cast_sub,he,sub_self])
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hh (by omega))

theorem no_overlap (hn : 20 ≤ n) (hf : Far x y) (hx : Close z x) (hy : Close z y) : False := by
  obtain ⟨d,hd,hd',he⟩ := hf
  obtain ⟨a,ha,ha',hx⟩ := hx
  obtain ⟨b,hb,hb',hy⟩ := hy
  rw [hx,add_assoc,←Int.cast_add,hy] at he
  have := mod_small hn (add_left_cancel he) (by omega) (by omega)
  omega

theorem ring_close {r : ℕ} (hr : r ≤ 2) (h : RingAt r x y) : Close x y := by
  obtain ⟨u,rfl,hu⟩ := h
  have := hu 0
  exact ⟨u 0,by omega,by omega,rfl⟩

theorem different (hn : 20 ≤ n) (a : RingAt 1 x y) (b : RingAt 2 x y) : y = x := by
  obtain ⟨u,rfl,hu⟩ := a
  obtain ⟨v,he,hv⟩ := b
  have hh := add_left_cancel he
  ext i
  have ha := hu i
  have hb := hv i
  have eq : (u i : ZMod (n+1)) = v i := congrFun hh i
  have hi := mod_small hn eq (by omega) (by omega)
  have hf : u i = 0 := by omega
  simp [rot,hf]

theorem arm_ring (r : Radius) (i : Axis) (x : Site n) :
    RingAt (r.steps n) x (x + rot n (arm i r n)) ∧
    RingAt (r.steps n) x (x + rot n (-arm i r n)) := by
  constructor <;> refine ⟨_,rfl,fun j => ?_⟩ <;> by_cases h : i = j <;> simp [arm,h]

theorem next_close (x : Site n) {a b : Offset}
    (ha : -1 ≤ a 0 ∧ a 0 ≤ 1) (hb : -1 ≤ b 0 ∧ b 0 ≤ 1) :
    Close x (x + rot n a + rot n b) := by
  refine ⟨a 0 + b 0,by omega,by omega,?_⟩
  simp [rot,add_assoc]

theorem moved_far (x : Site n) {a b : Offset} (ha : a 0 = 8)
    (hb : -1 ≤ b 0 ∧ b 0 ≤ 1) : Far x (x + rot n a + rot n b) := by
  refine ⟨a 0 + b 0,by omega,by omega,?_⟩
  simp [rot,add_assoc]

#print axioms close_self
#print axioms mod_small
#print axioms no_overlap
#print axioms ring_close
#print axioms different
#print axioms arm_ring
#print axioms next_close
#print axioms moved_far

end ADM.Split
