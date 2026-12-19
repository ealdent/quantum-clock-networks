import Std

/-!
A protected block is listed once on each side of a reversible change. Both lists
are permutations of its microstates. Their aligned rows specify a bijection of
slots, including multiplicities. The maximizing witness exchanges two equal-sized
subsets in opposite directions and fixes the remainder. There is no assumption
of a chosen order of the physical states. All bounds use unnormalized counts.
-/
namespace Imbalance

variable {A : Type}

def diff (u v : List Bool) : Nat :=
  (List.zipWith (fun x y => x != y) u v).count true

theorem diff_bound (s : Bool) (u v : List Bool) :
    diff u v ≤ u.count s + v.count s := by
  induction u generalizing v with
  | nil => simp [diff]
  | cons a u ih =>
    cases v with
    | nil => simp [diff]
    | cons b v =>
      have t := ih v
      unfold diff at *
      cases a <;> cases b <;> cases s <;>
        simp at * <;> omega

theorem diff_self (u : List Bool) : diff u u = 0 := by
  induction u with
  | nil => rfl
  | cons a u ih => simpa [diff,List.count_cons] using ih

theorem diff_append (a b c d : List Bool) (h : a.length = b.length) :
    diff (a ++ c) (b ++ d) = diff a b + diff c d := by
  unfold diff
  rw [List.zipWith_append h,List.count_append]

theorem diff_swap (u v w : List Bool) (k : Nat)
    (hu : u = List.replicate k true) (hv : v = List.replicate k false) :
    diff (u ++ (v ++ w)) (v ++ (u ++ w)) = 2*k := by
  subst u; subst v
  rw [diff_append _ _ _ _ (by simp),diff_append _ _ _ _ (by simp),diff_self]
  simp [diff, Nat.two_mul]

def optimum (b : A → Bool) (L : List A) : Nat :=
  2 * min ((L.map b).count true) ((L.map b).count false)

def loss (b : A → Bool) (L : List A) : Nat :=
  (((L.map b).count true : Int) - (L.map b).count false).natAbs

def Achieves (b : A → Bool) (L : List A) (n : Nat) : Prop :=
  ∃ x y, List.Perm x L ∧ List.Perm y L ∧ diff (x.map b) (y.map b) = n

theorem max_bound {b : A → Bool} {L : List A} {n : Nat} (h : Achieves b L n) :
    n ≤ optimum b L := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  have t (s : Bool) := diff_bound s (u.map b) (v.map b)
  have a := t true
  have c := t false
  rw [(hu.map b).count_eq,(hv.map b).count_eq] at a c
  unfold optimum
  omega

theorem counts (b : A → Bool) (L : List A) :
    (L.map b).count true = (L.filter b).length ∧
    (L.map b).count false = (L.filter fun a => !b a).length := by
  induction L with
  | nil => simp
  | cons a l ih =>
    cases h : b a <;> simp [h,ih.1,ih.2]

theorem complement (b : A → Bool) (L : List A) :
    optimum b L + loss b L = L.length := by
  have pa := (List.filter_append_perm b L).length_eq
  rw [List.length_append] at pa
  unfold optimum loss
  have h := counts b L
  omega

theorem reassemble (U V : List A) (k : Nat) :
    List.Perm (U.take k ++ (V.take k ++ (U.drop k ++ V.drop k))) (U ++ V) := by
  have a := (List.perm_append_comm (l₁ := V.take k) (l₂ := U.drop k)).append_right (V.drop k)
  rw [List.append_assoc,List.append_assoc] at a
  have t := a.append_left (U.take k)
  rw [List.take_append_drop,← List.append_assoc (U.take k) (U.drop k) V, List.take_append_drop] at t
  exact t

theorem swap_prefix (U V W : List A) :
    List.Perm (V ++ (U ++ W)) (U ++ (V ++ W)) := by
  rw [← List.append_assoc,← List.append_assoc]
  exact List.perm_append_comm.append_right _

theorem attain (b : A → Bool) (L : List A) : Achieves b L (optimum b L) := by
  let p := L.filter b
  let m := L.filter fun a => !b a
  let k := min p.length m.length
  have cp : p.map b = List.replicate p.length true :=
    List.map_eq_replicate_iff.mpr (fun _ hx => (List.mem_filter.mp hx).2)
  have cm : m.map b = List.replicate m.length false := by
    apply List.map_eq_replicate_iff.mpr
    intro x hx
    have eq := (List.mem_filter.mp hx).2
    simpa using eq
  have up : (p.take k).map b = List.replicate k true := by
    rw [List.map_take,cp,List.take_replicate,Nat.min_eq_left (Nat.min_le_left _ _)]
  have um : (m.take k).map b = List.replicate k false := by
    rw [List.map_take,cm,List.take_replicate,Nat.min_eq_left (Nat.min_le_right _ _)]
  have t := (reassemble p m k).trans (List.filter_append_perm b L)
  refine ⟨_,_,t,(swap_prefix _ _ _).trans t,?_⟩
  simp only [List.map_append,optimum,(counts b L).1,(counts b L).2]
  exact diff_swap _ _ _ k up um

/-- A legal permutation acts separately on each protected block. -/
inductive Feasible (b : A → Bool) : List (List A) → Nat → Prop where
  | nil : Feasible b [] 0
  | step {L M n t} (h : Achieves b L n) (r : Feasible b M t) :
      Feasible b (L :: M) (n + t)

def sumOver {B : Type} (f : B → Nat) : List B → Nat
  | [] => 0
  | a :: L => f a + sumOver f L

theorem attain_all (b : A → Bool) (M : List (List A)) :
    Feasible b M (sumOver (optimum b) M) := by
  induction M with
  | nil => exact .nil
  | cons L M ih => exact .step (attain b L) ih

theorem upper_all {b : A → Bool} {M : List (List A)} {n : Nat}
    (h : Feasible b M n) : n ≤ sumOver (optimum b) M := by
  induction h with
  | nil => exact Nat.le_refl 0
  | step a _ ih => exact Nat.add_le_add (max_bound a) ih

theorem complement_all (b : A → Bool) (M : List (List A)) :
    sumOver (optimum b) M + sumOver (loss b) M = sumOver List.length M := by
  induction M with
  | nil => rfl
  | cons L M ih =>
    simp only [sumOver]
    have a := complement b L
    omega

/-- Clearing the common denominator D, the least failed fraction is
the sum of the absolute sign imbalances divided by D whenever D > 0. -/
theorem minimum_failures (b : A → Bool) (M : List (List A)) :
    (∃ n, Feasible b M n ∧ n + sumOver (loss b) M = sumOver List.length M) ∧
    (∀ n, Feasible b M n → n + sumOver (loss b) M ≤ sumOver List.length M) := by
  constructor
  · exact ⟨_,attain_all b M,complement_all b M⟩
  · intro n h
    rw [← complement_all b M]
    exact Nat.add_le_add_right (upper_all h) _

theorem full_iff (b : A → Bool) (M : List (List A)) :
    Feasible b M (sumOver List.length M) ↔
      ∀ L ∈ M, (L.map b).count true = (L.map b).count false := by
  have van : sumOver (loss b) M = 0 ↔
      ∀ L ∈ M, (L.map b).count true = (L.map b).count false := by
    induction M with
    | nil => simp [sumOver]
    | cons L M ih =>
      rw [List.forall_mem_cons, ← ih]
      simp only [sumOver,loss]
      omega
  rw [← van]
  constructor
  · intro h
    have t := (minimum_failures b M).2 _ h
    omega
  · intro h
    have t := complement_all b M
    rw [h,Nat.add_zero] at t
    rw [← t]
    exact attain_all b M

/-- Blockwise binary classifier. The blocks may be indexed even when two
carry identical counts. Each occurrence gets its own prediction. -/
def bias (b : A → Bool) (L : List A) : Int :=
  ((L.map b).count true : Int) - (L.map b).count false

def majority (b : A → Bool) (L : List A) : Bool :=
  decide (0 ≤ bias b L)

def score (b : A → Bool) : List (List A) → List Bool → Int
  | L :: M, x :: xs => (if x then bias b L else -(bias b L)) + score b M xs
  | _, _ => 0

theorem dual (b : A → Bool) (M : List (List A)) :
    score b M (M.map (majority b)) = (sumOver (loss b) M : Int) ∧
    ∀ choice, (score b M choice).natAbs ≤ sumOver (loss b) M := by
  induction M with
  | nil => simp [score,sumOver]
  | cons L M ih =>
    have eq : loss b L = (bias b L).natAbs := rfl
    constructor
    · simp only [List.map_cons,score,ih.1,sumOver,eq]
      unfold majority
      split <;> simp_all <;> omega
    · intro choice
      cases choice with
      | nil => simp [score]
      | cons x xs =>
        have h := ih.2 xs
        simp only [score,sumOver,eq]
        split <;> omega

theorem nonzero_cost {b : A → Bool} {M : List (List A)}
    (h : ¬ Feasible b M (sumOver List.length M)) :
    1 ≤ sumOver (loss b) M := by
  have t := complement_all b M
  have a := attain_all b M
  by_cases z : sumOver (loss b) M = 0
  · rw [z,Nat.add_zero] at t
    rw [t] at a
    exact False.elim (h a)
  · omega

theorem even_optimum (b : A → Bool) (M : List (List A)) :
    ∃ k : Nat, sumOver (optimum b) M = 2*k := by
  induction M with
  | nil => exact ⟨0,rfl⟩
  | cons L M ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨min ((L.map b).count true) ((L.map b).count false) + k,?_⟩
    rw [sumOver,hk,optimum,Nat.mul_add]

theorem even_obstruction {b : A → Bool} {M : List (List A)} {k : Nat}
    (h : ¬ Feasible b M (sumOver List.length M)) (size : sumOver List.length M = 2*k) :
    2 ≤ sumOver (loss b) M := by
  have nz := nonzero_cost h
  have t := complement_all b M
  obtain ⟨m,hm⟩ := even_optimum b M
  omega

#print axioms diff_bound
#print axioms diff_self
#print axioms diff_append
#print axioms diff_swap
#print axioms max_bound
#print axioms counts
#print axioms complement
#print axioms reassemble
#print axioms swap_prefix
#print axioms attain
#print axioms attain_all
#print axioms upper_all
#print axioms complement_all
#print axioms minimum_failures
#print axioms full_iff
#print axioms dual
#print axioms nonzero_cost
#print axioms even_optimum
#print axioms even_obstruction
end Imbalance

