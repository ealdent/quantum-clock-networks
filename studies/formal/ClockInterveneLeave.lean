import Formal.ClockInterveneKick

/-! Copy the tag into an initially blank register, apply the inverse
readout only to the original lab and trace the copy. The same map
results from an independent unrevealed fair phase flip. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

/-- A controlled bit flip is reversible and leaves the lab untouched. -/
def note (info coin : Bool) : Lab × Bool ≃ Lab × Bool where
  toFun i := (i.1,i.2 ^^ tag info coin i.1)
  invFun i := (i.1,i.2 ^^ tag info coin i.1)
  left_inv i := by simp
  right_inv i := by simp

theorem note_blank (info coin : Bool) (i : Lab) :
    note info coin (i,false) = (i,tag info coin i) := by simp [note]

theorem kernel_tag (a b : Bool) :
    (if a = b then (1:ℂ) else 0) = (1 + sgn a * conj (sgn b))/2 := by
  cases a <;> cases b <;> norm_num [sgn]

def path (a : Bool) (p : Pair) (j t : Lab) :=
  contact a (p,false) t * conj (contact a j t)

def returned (a info coin : Bool) (p : Pair) (j : Lab) (r : Bool) :=
  ∑ t, if tag info coin t = r then path a p j t else 0

/-- The entry at j,k of the output for input |p⟩⟨q|. The answer
bit stays in the lab. Only the new record is ignored. -/
def channel (a info coin : Bool) (p q : Pair) (j k : Lab) :=
  ∑ r, returned a info coin p j r * conj (returned a info coin q k r)

theorem tag_trace (a info coin : Bool) (p q : Pair) (j k : Lab) :
    channel a info coin p q j k =
    ∑ t, ∑ u, path a p j t * conj (path a q k u) *
      (if tag info coin t = tag info coin u then (1:ℂ) else 0) := by
  have m (r : Bool) :
      returned a info coin p j r * conj (returned a info coin q k r) =
      ∑ t, ∑ u, (if tag info coin t = r then path a p j t else 0) *
        conj (if tag info coin u = r then path a q k u else 0) := by
    rw [returned,returned,map_sum,sum_mul]
    exact sum_congr rfl fun _ _ => mul_sum _ _ _
  simp only [channel,m,Fintype.sum_bool,← sum_add_distrib]
  refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
  cases tag info coin t <;> cases tag info coin u <;> simp

theorem back_path (a info coin : Bool) (p : Pair) (j : Lab) :
    back a info coin p j = ∑ t, path a p j t * sgn (tag info coin t) :=
  sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem channel_eq (a info coin : Bool) (p q : Pair) (j k : Lab) :
    channel a info coin p q j k =
      (back a false false p j * conj (back a false false q k) +
       back a info coin p j * conj (back a info coin q k)) / 2 := by
  have m (f g : Lab → ℂ) :
      (∑ i, f i) * conj (∑ j, g j) = ∑ i, ∑ j, f i * conj (g j) := by
    rw [map_sum,sum_mul]
    exact sum_congr rfl fun _ _ => mul_sum _ _ _
  have s (u : Lab) : sgn (tag false false u) = 1 := by simp [tag,sgn]
  simp only [tag_trace,back_path,m,s,kernel_tag,← sum_add_distrib,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [map_mul,map_mul,map_one]; ring

end ClockNetwork.Intervene.PairTest
