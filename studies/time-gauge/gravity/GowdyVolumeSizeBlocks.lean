import GowdyVolumeJoinedBase

/-! # Two independent periodic systems differ from one ring at only two links -/
noncomputable section
namespace ADM.Gowdy.VolumeSize
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open VolumeJoined VolumeSeam
variable {N M : ℕ} [NeZero N] [NeZero M]

def block (N M : ℕ) : (ZMod N ⊕ ZMod M) → ZMod (N+M)
  | .inl i => (i.val : ZMod (N+M))
  | .inr j => ((N+j.val : ℕ) : ZMod (N+M))

theorem bijective (N M : ℕ) [NeZero N] [NeZero M] : Function.Bijective (block N M) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp only [Fintype.card_sum,ZMod.card]⟩
  have hl (i : ZMod N) : (block N M (.inl i)).val = i.val :=
    ZMod.val_natCast_of_lt (lt_of_lt_of_le i.val_lt (Nat.le_add_right _ _))
  have hr (j : ZMod M) : (block N M (.inr j)).val = N+j.val :=
    ZMod.val_natCast_of_lt (Nat.add_lt_add_left j.val_lt _)
  rintro (i|j) (k|l) h <;> have he := congrArg ZMod.val h
  · rw [hl,hl] at he
    exact congrArg Sum.inl (ZMod.val_injective N he)
  · rw [hl,hr] at he
    have := i.val_lt
    omega
  · rw [hr,hl] at he
    have := k.val_lt
    omega
  · rw [hr,hr] at he
    exact congrArg Sum.inr (ZMod.val_injective M (Nat.add_left_cancel he))

def join (N M : ℕ) [NeZero N] [NeZero M] : (ZMod N ⊕ ZMod M) ≃ ZMod (N+M) :=
  Equiv.ofBijective _ (bijective N M)

theorem successor {i : ZMod N} (h : i ≠ -1) : (i+1).val = i.val+1 := by
  have hi := i.val_lt
  have hx : i.val+1 ≠ N := by
    intro he
    apply h
    apply eq_neg_of_add_eq_zero_left
    have hh := congrArg (fun j : ℕ => (j : ZMod N)) he
    simpa using hh
  rw [← ZMod.val_natCast_of_lt (n := N) (a := i.val+1) (by omega)]
  simp only [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]

theorem few (N M : ℕ) [NeZero N] [NeZero M] : Few (VolumeJoined.next (join N M)) := by
  let e := join N M
  refine ⟨{e (.inl (-1)),e (.inr (-1))},?_,?_⟩
  · exact (Finset.card_insert_le _ _).trans (by simp)
  rintro x hx
  obtain ⟨i|j,rfl⟩ := e.surjective x
  · rw [VolumeJoined.next_left]
    have hi : i ≠ -1 := by rintro rfl; simp at hx
    change (((i+1).val : ℕ) : ZMod (N+M)) = (i.val : ZMod (N+M)) + 1
    rw [successor hi,Nat.cast_add,Nat.cast_one]
  · rw [VolumeJoined.next_right]
    have hj : j ≠ -1 := by rintro rfl; simp at hx
    change ((N+(j+1).val : ℕ) : ZMod (N+M)) = ((N+j.val : ℕ) : ZMod (N+M)) + 1
    rw [successor hj,← Nat.add_assoc,Nat.cast_add _ 1,Nat.cast_one]

#print axioms block
#print axioms bijective
#print axioms join
#print axioms successor
#print axioms few

end ADM.Gowdy.VolumeSize
