import Formal.ClockRelay

/-!
Sum over every particle location, including all dormant and
unsuccessful trials. The two directions give two disjoint families of
triples. Each family is counted by a binomial coefficient.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Circle
open Token

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

omit [NeZero n] [Fact (2 < n)] in
section

theorem hockey (n d k : ℕ) :
    (∑ a ∈ range n, (a+1-d).choose (k+1)) = (n+1-d).choose (k+2) := by
  induction n with
  | zero =>
    rw [sum_range_zero,Nat.choose_eq_zero_of_lt (by omega)]
  | succ m ih =>
    rw [sum_range_succ,ih]
    by_cases h : d ≤ m+1
    · rw [show m.succ+1-d = (m+1-d)+1 by omega,Nat.choose_succ_succ,add_comm]
    rw [Nat.choose_eq_zero_of_lt (by omega : m+1-d < k+2),
        Nat.choose_eq_zero_of_lt (by omega : m+1-d < k+1),
        Nat.choose_eq_zero_of_lt (by omega : m.succ+1-d < k+2),zero_add]

theorem tally (n d : ℕ) :
    (∑ g : Gap n, (lo g+1-d)) = (n+1-d).choose 3 := by
  have inner (m : ℕ) : (∑ a : Fin m, (a.val+1-d)) = (m+1-d).choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun a => a+1-d)]
    simpa using hockey m d 0
  rw [Fintype.sum_sigma]
  simp only [lo,inner]
  rw [Fin.sum_univ_eq_sum_range (fun b => (b+1-d).choose 2)]
  exact hockey _ _ 1

def mirror (g : Gap n) : Gap n :=
  have m := margins g
  ⟨⟨n-1-lo g,by omega⟩,⟨n-1-hi g,show n-1-hi g < n-1-lo g by omega⟩⟩

theorem mirror_twice (g : Gap n) : mirror (mirror g) = g := by
  obtain ⟨⟨b,bn⟩,⟨a,ab⟩⟩ := g
  change a < b at ab
  simp only [mirror,lo,hi]
  have k : n-1-(n-1-b) = b := by omega
  have r : n-1-(n-1-a) = a := by omega
  congr 1
  · exact Fin.ext k
  have ext' {x y : ℕ} (eq : x = y) (i : Fin x) (j : Fin y) (z : i.val = j.val) : HEq i j := by
    subst y; exact heq_of_eq (Fin.ext z)
  exact ext' k _ _ r

theorem back_tally (n d : ℕ) :
    (∑ g : Gap n, (n - (d + hi g))) = (n+1-d).choose 3 := by
  rw [← tally]
  let e : Gap n ≃ Gap n := ⟨mirror,mirror,mirror_twice,mirror_twice⟩
  apply Fintype.sum_equiv e
  intro g
  change n-(d+hi g) = (n-1-hi g)+1-d
  have m := margins g
  omega

theorem less (n k : ℕ) (h : k ≤ n) :
    (∑ v : Fin n, if v.val < k then 1 else 0 : ℕ) = k := by
  rw [Fin.sum_univ_eq_sum_range (fun v => if v < k then (1:ℕ) else 0),← sum_filter]
  have e : (range n).filter (· < k) = range k := by
    ext; simp only [mem_filter,mem_range]; omega
  rw [e]; simp

end

omit [Fact (2 < n)] in
section

def inCoord (i : ZMod n) : ZMod n ≃ Fin n :=
  Equiv.ofBijective (fun t => ⟨pos t i,pos_lt ..⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => rev_inj i (congrArg Fin.val h),by rw [ZMod.card,Fintype.card_fin]⟩)

def outCoord (i : ZMod n) : ZMod n ≃ Fin n :=
  Equiv.ofBijective (fun t => ⟨pos i t,pos_lt ..⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => pos_inj i (congrArg Fin.val h),by rw [ZMod.card,Fintype.card_fin]⟩)

theorem fixed_direct (g : Gap n) (i j : ZMod n) :
    (∑ t, if direct t g i j then (1:ℕ) else 0) = lo g+1-pos i j := by
  have m := margins g
  apply Eq.trans _ (less n (lo g+1-pos i j) (by omega))
  refine Fintype.sum_equiv (inCoord i) _ _ fun t => ?_
  change (if direct t g i j then (1:ℕ) else 0) =
    if pos t i < lo g+1-pos i j then 1 else 0
  rw [show direct t g i j ↔ pos t i < lo g+1-pos i j by unfold direct; omega]
  split_ifs <;> rfl

theorem fixed_reverse (g : Gap n) (i j : ZMod n) :
    (∑ t, if reverse t g i j then (1:ℕ) else 0) = n - (pos j i + hi g) := by
  apply Eq.trans _ (less n (n-(pos j i + hi g)) (by omega))
  refine Fintype.sum_equiv (outCoord i) _ _ fun t => ?_
  change (if reverse t g i j then (1:ℕ) else 0) =
    if pos i t < n-(pos j i + hi g) then 1 else 0
  rw [show reverse t g i j ↔ pos i t < n-(pos j i + hi g) by unfold reverse; omega]
  split_ifs <;> rfl

theorem arrivals {i j : ZMod n} (e : i ≠ j) :
    (∑ t, ∑ g : Gap n, if direct t g i j ∨ reverse t g i j then (1:ℕ) else 0) =
      (n+1-pos i j).choose 3 + (n+1-pos j i).choose 3 := by
  have disjoint (t) (g : Gap n) :
      (if direct t g i j ∨ reverse t g i j then (1:ℕ) else 0) =
      (if direct t g i j then 1 else 0) + if reverse t g i j then 1 else 0 := by
    by_cases a : direct t g i j
    · have z : ¬reverse t g i j := fun h => exclusive e a h
      simp [a,z]
    simp [a]
  rw [sum_comm]
  simp only [disjoint,sum_add_distrib,fixed_direct,fixed_reverse,tally,back_tally]

end

end ClockNetwork.Circle
