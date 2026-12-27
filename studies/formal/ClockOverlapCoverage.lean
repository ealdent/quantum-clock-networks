import Formal.ClockOverlapOffsets

/-! A sharp information threshold. An arbitrary line of n banks
reveals all n lamp answers, including any last one inferred by parity.
This statement uses no distribution over compatible lines. -/
noncomputable section
namespace ClockNetwork.Overlap.Stack
open Wire Resident RingPair
open Resident.Ring (Mask turn Good bad ahead back)
variable {n m : ℕ}

variable [NeZero m] {s t : Line n m}
def visible (s : Line n m) := fun j => (s j).record
def exposed (s : Line n m) (i : Fin n) := ∃ k, (s k).flags i = true

theorem seen_of_mark {k : ℕ} (u : k+1 < m) {i : Fin n} (d : mark s k i) :
    exposed s i := by
  unfold mark at d
  rw [bank,bank,dif_pos (by omega),dif_pos u] at d
  by_cases p : (s ⟨k,by omega⟩).flags i = true
  · exact ⟨_,p⟩
  · exact ⟨⟨k+1,u⟩,by simpa [Bool.eq_false_iff.mpr p] using d⟩

theorem covers (h : 2 ≤ n) (a : Valid s) (l : n ≤ m) :
    ∃ i, ∀ j, j ≠ i → exposed s j := by
  obtain ⟨i,d⟩ := occurs h a (k := 0) (by omega)
  let e (k : Fin n) := (offset (label s))^[k.val] i
  have p : Function.Injective e := fun x y t =>
    Fin.ext (separate (label s) i x.isLt y.isLt t)
  refine ⟨e ⟨n-1,by omega⟩,fun j ne => ?_⟩
  obtain ⟨k,rfl⟩ := Finite.surjective_of_injective p j
  have q : k.val ≠ n-1 := fun v => ne (congrArg e (Fin.ext v))
  exact seen_of_mark (k := 0+k.val) (by omega) (progression h a d k.val (by omega))

theorem direct (h : 2 ≤ n) (a : Valid s) (l : n < m) (j : Fin n) :
    exposed s j := by
  obtain ⟨i,d⟩ := occurs h a (k := 0) (by omega)
  let e (k : Fin n) := (offset (label s))^[k.val] i
  have p : Function.Injective e := fun x y t =>
    Fin.ext (separate (label s) i x.isLt y.isLt t)
  obtain ⟨k,rfl⟩ := Finite.surjective_of_injective p j
  exact seen_of_mark (k := 0+k.val) (by omega) (progression h a d k.val (by omega))

theorem report [NeZero n] (h : 2 ≤ n) (a : Valid s) (k : Fin m) :
    visible s k = view (s k).flags (s 0).data := by
  rw [visible,readout,same_world h a]

theorem knows_all [NeZero n] (h : 2 ≤ n) (l : n ≤ m) (a : Valid s) (b : Valid t)
    (eq : visible s = visible t) : (s 0).data = (t 0).data := by
  have v (k : Fin m) : view (s k).flags (s 0).data = view (s k).flags (t 0).data := by
    have p := congrFun eq k
    rw [report h a,report h b] at p
    have w : (s k).flags = (t k).flags := congrArg (fun r => r.1.flag) p
    rwa [← w] at p
  obtain ⟨p,q,r,_⟩ := Pair.equal.mp (v 0)
  obtain ⟨i,d⟩ := covers h a l
  have aux (j : Fin n) (ne : j ≠ i) : (s 0).source j = (t 0).source j := by
    obtain ⟨k,u⟩ := d j ne
    exact lit (v k) u
  let mask : Mask n := fun j => decide (j ≠ i)
  have same : view mask (s 0).data = view mask (t 0).data :=
    Pair.equal.mpr ⟨p,q,r,fun j u => aux j (of_decide_eq_true u)⟩
  have z : (s 0).source i = (t 0).source i :=
    last (i := i) (fun j u => by simp [mask,u]) same
  exact World.ext (funext fun j => if u : j = i then u ▸ z else aux j u) p q

end ClockNetwork.Overlap.Stack
