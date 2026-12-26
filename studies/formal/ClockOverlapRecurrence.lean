import Formal.ClockOverlapStackLaw

/-! A full circuit of sites complements every flag. Both orientations
therefore give the same bank n places away. This is a statement
about which rows can coexist on a spatial line. -/
noncomputable section
namespace ClockNetwork.Overlap.Stack
open Wire Resident RingPair
open Resident.Ring (Mask turn Good bad ahead back)
variable {n m : ℕ}

theorem wrap (i : Fin n) : back^[n] i = i := by
  have hi := i.isLt
  have p := position false i (show n-1 < n by omega)
  change (back^[n-1] i).val = if n-1 ≤ i.val then i.val-(n-1) else i.val+n-(n-1) at p
  have t : back^[n] i = back (back^[n-1] i) := by
    simpa only [show (n-1).succ = n by omega] using Function.iterate_succ_apply' back (n-1) i
  rw [t]
  simp only [back,Fin.ext_iff]
  split_ifs at * <;> omega

theorem crossed (x : Word n) (i : Fin n) {k : ℕ} (t : k ≤ n) :
    ((face true)^[k] x).flags i =
    (decide (i.val < k) ^^ x.flags (back^[k] i)) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (Ring.seam i ^^ ((face true)^[k] x).flags (back i)) = _
    rw [ih (back i) (by omega),Function.iterate_succ_apply back]
    have p : (Ring.seam i ^^ decide ((back i).val < k)) = decide (i.val < k+1) := by
      by_cases a : i.val = 0
      · simp [Ring.seam,back,a,show ¬ n-1 < k by omega]
      · simp [Ring.seam,back,a]; omega
    rw [← Bool.xor_assoc,p]

def inverted (x : Word n) := {x with flags := fun i => !x.flags i}

theorem full_turn (x : Word n) : (face true)^[n] x = inverted x := by
  have u (k : ℕ) :
      (face true)^[k] x = {x with flags := ((face true)^[k] x).flags} := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      generalize (face true)^[k] x = y at *
      rw [ih]
      rfl
  have d : ((face true)^[n] x).flags = fun i => !x.flags i := by
    funext i
    rw [crossed x i le_rfl,wrap]
    simp [i.isLt]
  exact (u n).trans (by rw [d];rfl)

theorem both_ways (b : Bool) (x : Word n) : (face b)^[n] x = inverted x := by
  cases b
  · have t : (face false)^[n] ((face true)^[n] (inverted x)) = inverted x :=
      Function.LeftInverse.iterate (Equiv.symm_apply_apply (face true)) n _
    rwa [full_turn,show inverted (inverted x) = x by simp [inverted]] at t
  · exact full_turn _

variable [NeZero m] {s : Line n m}

theorem repeat_bank (h : 2 ≤ n) (a : Valid s) {k : ℕ} (r : k+n < m) :
    bank s (k+n) = inverted (bank s k) := by
  have d : ∀ j, k+j < m → bank s (k+j) = (face (label s))^[j] (bank s k) := by
    intro j v
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',← ih (by omega)]
      exact adjacent h a v
  exact (d n r).trans (both_ways _ _)

end ClockNetwork.Overlap.Stack
