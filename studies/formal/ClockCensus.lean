import Formal.ClockAmbiguity
import Formal.ClockGapLimit

/-!
Count the number of occupied records directly from the word. A
nonempty block of k records admits k possible roots. The additional
all-dormant case has the same weight as a single root placement.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Records
open Token Program Circle Hands

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

def lengthOf (z : Pattern (graph n)) := (active z.val.2).card

omit [Fact (2 < n)] [NeZero n] in
section

def swapSize (g : Gap n) : Gap n :=
  ⟨⟨n-hi g+lo g,by have := margins g; omega⟩,
   ⟨lo g,show lo g < n-hi g+lo g by have := margins g; omega⟩⟩

theorem swap_twice (g : Gap n) : swapSize (swapSize g) = g := by
  obtain ⟨⟨b,bn⟩,⟨a,ab⟩⟩ := g
  change a < b at ab
  simp only [swapSize,lo,hi]
  have e : n-(n-b+a)+a = b := by omega
  congr 1
  · exact Fin.ext e
  have ext' {x y : ℕ} (p : x = y) (i : Fin x) (j : Fin y) (z : i.val = j.val) :
      HEq i j := by subst y; exact heq_of_eq (Fin.ext z)
  exact ext' e _ _ rfl

theorem by_length (L : ℕ → ℝ) :
    (∑ g : Gap n, L (n-hi g+lo g)) = ∑ k ∈ range n, k * L k := by
  let e : Gap n ≃ Gap n := ⟨swapSize,swapSize,swap_twice,swap_twice⟩
  refine Eq.trans (Equiv.sum_comp e (fun g => L (hi g))) ?_
  rw [Fintype.sum_sigma]
  simp only [hi,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact Fin.sum_univ_eq_sum_range (fun k => k * L k) n
end

theorem occupied (t : ZMod n) (g : Gap n) :
    lengthOf (choose t (some g)) = n-hi g+lo g := by
  have h := margins g
  have e (i : ZMod n) :
      ((if openAt t g i then 1 else 0) + (if pos t i < hi g+1 then 1 else 0) : ℕ) =
        1 + (if pos t i < lo g+1 then 1 else 0) := by
    unfold openAt; split_ifs <;> omega
  have s (k) (u : k ≤ n) : (∑ i, if pos t i < k then 1 else 0 : ℕ) = k := by
    refine Eq.trans ?_ (less n k u)
    exact Fintype.sum_equiv (outCoord t) _ _ (fun _ => rfl)
  have p := sum_congr (s₁:=univ) rfl (fun i _ => e i)
  rw [sum_add_distrib,sum_add_distrib,s _ (show hi g+1 ≤ n by omega),
    s _ (show lo g+1 ≤ n by omega),sum_const,card_univ,ZMod.card,smul_eq_mul,mul_one] at p
  change (active (word t g)).card = _
  rw [active,card_filter]
  simp only [word_active]
  omega

def mean (n : ℕ) [NeZero n] [Fact (2 < n)] (P : Pattern (graph n) → ℝ) :=
  (∑ z, P z) / casesCount n

theorem census (L : ℕ → ℝ) :
    mean n (fun z => L (lengthOf z)) =
      (L 0 + ∑ k ∈ range n, k * L k) / Circle.multiplicity n := by
  have s (t : ZMod n) : lengthOf (choose t none) = 0 := by
    change (active (blank (graph n) Unit)).card = _
    rw [active_blank,card_empty]
  rw [mean,← Equiv.sum_comp (pictures n) (fun z => L (lengthOf z)),Fintype.sum_prod_type]
  change (∑ t : ZMod n, ∑ g : Option (Gap n), L (lengthOf (choose t g))) / _ = _
  simp only [Fintype.sum_option,s,occupied,by_length,sum_const,card_univ,
    ZMod.card,nsmul_eq_mul,casesCount,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Circle.multiplicity]
  rw [mul_div_mul_left _ _ (show (n:ℝ) ≠ 0 by exact_mod_cast NeZero.ne n)]

omit [NeZero n] [Fact (2 < n)] in
theorem moment (n : ℕ) :
    (∑ k ∈ range n, (k:ℝ)*k) = (2*(n:ℝ)-1)*(n.choose 2:ℝ)/3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,show k.succ.choose 2 = k.choose 1 + k.choose 2 from
      Nat.choose_succ_succ _ 1,Nat.choose_one_right]
    push_cast; linarith [choose_two k]

theorem mean_size :
    mean n (fun z => (lengthOf z:ℝ)) =
      (2*(n:ℝ)-1)*(n.choose 2:ℝ)/3 / Circle.multiplicity n := by
  rw [census (fun k => (k:ℝ)),Nat.cast_zero,zero_add,moment]

theorem short (k : ℕ) (h : k < n) :
    mean n (fun z => if lengthOf z ≤ k then 1 else 0) =
      (1 + ((k+1).choose 2 : ℝ)) / Circle.multiplicity n := by
  rw [census (fun i => if i ≤ k then 1 else 0),if_pos (Nat.zero_le _)]
  have e : (range n).filter (· ≤ k) = range (k+1) := by ext i; simp; omega
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,e]
  rw [← Nat.cast_sum,Finset.sum_range_id, Nat.choose_two_right]

theorem exact_size (k : ℕ) (h : k < n) :
    mean n (fun z => if lengthOf z = k then 1 else 0) =
      (if k = 0 then 1 else (k:ℝ)) / Circle.multiplicity n := by
  rw [census (fun i => if i = k then 1 else 0)]
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_range,h,if_true]
  by_cases z : k = 0
  · simp [z]
  simp [z,Ne.symm z]

end ClockNetwork.Records
