import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith

/-! # A finite Hermitian model separating all words through a given degree -/
noncomputable section
namespace ADM.Quantum.LieCompress
open Matrix
open scoped BigOperators Matrix ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2500

abbrev Mat (I : Type) := Matrix I I ℂ

section
variable {ι I : Type} [Fintype I] [DecidableEq I]

/-- Ordered product, with the leftmost letter on the left. -/
def word (A : ι → Mat I) : List ι → Mat I
  | [] => 1
  | i::w => A i * word A w

theorem word_append (A : ι → Mat I) (v w : List ι) :
    word A (v ++ w) = word A v * word A w := by
  induction v with
  | nil => simp [word]
  | cons i v ih => simp only [List.cons_append,word,ih,Matrix.mul_assoc]

theorem word_reverse {A : ι → Mat I} (h : ∀ i, (A i).IsHermitian) (w : List ι) :
    word A w.reverse = (word A w)ᴴ := by
  induction w with
  | nil => simp [word]
  | cons i v ih =>
    rw [List.reverse_cons,word_append,ih,word,word,word,conjTranspose_mul,(h i).eq,mul_one]

theorem word_scale (A : ι → Mat I) (r : ℝ) (w : List ι) :
    word (fun i => r • A i) w = (r^w.length) • word A w := by
  induction w with
  | nil => simp [word]
  | cons i v ih =>
    rw [word,word,ih,Matrix.smul_mul,Matrix.mul_smul,smul_smul,List.length_cons,pow_succ']

end

variable (ι : Type) [Fintype ι] [DecidableEq ι]

def words : ℕ → Finset (List ι)
  | 0 => {[]}
  | d+1 => insert [] (Finset.univ.biUnion fun i : ι =>
      (words d).image fun w => i::w)

variable {ι}

theorem mem_words (d : ℕ) (w : List ι) : w ∈ words ι d ↔ w.length ≤ d := by
  induction d generalizing w with
  | zero => simp [words]
  | succ d ih =>
    cases w with
    | nil => simp [words]
    | cons i w => simp [words,ih]

abbrev Tree (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) := ↥(words ι d)

def root (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) : Tree ι d :=
  ⟨[],(mem_words d []).mpr (Nat.zero_le _)⟩

instance tree_inhabited (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) :
    Inhabited (Tree ι d) := ⟨root ι d⟩

/-- The prefix adjacency matrix creates or annihilates one letter. -/
def step (d : ℕ) (i : ι) : Mat (Tree ι d) := Matrix.of fun u v =>
  if u.val = i::v.val ∨ v.val = i::u.val then 1 else 0

theorem step_hermitian (d : ℕ) (i : ι) : (step d i).IsHermitian := by
  ext u v
  simp [step,or_comm]

theorem step_trace (d : ℕ) (i : ι) : (step d i).trace = 0 := by
  apply Finset.sum_eq_zero
  intro u _
  have hn : u.val ≠ i::u.val := by
    intro h
    have h' := congrArg List.length h
    simp at h'
  simp [step,hn]

theorem longest (d : ℕ) (w : List ι) (u : Tree ι d) (h : w.length ≤ u.val.length) :
    word (step d) w u (root ι d) = if u.val = w then 1 else 0 := by
  induction w generalizing u with
  | nil =>
    rw [word,Matrix.one_apply]
    simp only [Subtype.ext_iff,root]
  | cons i w ih =>
    rw [word,Matrix.mul_apply]
    by_cases e : u.val = i::w
    · have hw : w.length ≤ d := by
        have hu := (mem_words d u.val).mp u.property
        rw [e,List.length_cons] at hu
        exact (Nat.le_succ _).trans hu
      let v : Tree ι d := ⟨w,(mem_words d w).mpr hw⟩
      rw [Finset.sum_eq_single v]
      · rw [ih v le_rfl]
        simp [step,e,v]
      · intro r _ hr
        by_cases g : r.val = i::u.val
        · have hk : w.length < r.val.length := by rw [g,e];simp;omega
          rw [ih r hk.le,if_neg (fun f => (ne_of_gt hk) (congrArg List.length f)),mul_zero]
        have hg : u.val ≠ i::r.val := by
          intro k
          exact hr (Subtype.ext (List.cons.inj (k.symm.trans e)).2)
        simp [step,hg,g]
      · simp
    · rw [if_neg e]
      apply Finset.sum_eq_zero
      intro v _
      by_cases g : u.val = i::v.val
      · rw [g,List.length_cons,List.length_cons] at h
        rw [ih v (Nat.le_of_succ_le_succ h),if_neg (fun hv => e (by rw [g,hv])),mul_zero]
      by_cases k : v.val = i::u.val
      · have hk : w.length < v.val.length := by
          rw [k,List.length_cons]
          exact Nat.lt_succ_of_le ((Nat.le_succ _).trans h)
        rw [ih v hk.le,if_neg (fun f => (ne_of_gt hk) (congrArg List.length f)),mul_zero]
      simp [step,g,k]

def columns (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) : Mat (Tree ι d) :=
  Matrix.of fun v w => word (step d) w.val v (root ι d)

theorem columns_invertible (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) :
    (columns ι d)⁻¹ * columns ι d = 1 := by
  apply Matrix.nonsing_inv_mul
  rw [isUnit_iff_ne_zero]
  intro h
  obtain ⟨x,hx,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let S := Finset.univ.filter fun v => x v ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨v,hv⟩ := Function.ne_iff.mp hx
    exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  obtain ⟨u,hu,hmax⟩ := Finset.exists_max_image S (fun v => v.val.length) hS
  have h₀ := congrFun he u
  change ∑ v, columns ι d u v * x v = 0 at h₀
  rw [Finset.sum_eq_single u] at h₀
  · rw [columns,of_apply,longest d u.val u le_rfl,if_pos rfl,one_mul] at h₀
    exact (Finset.mem_filter.mp hu).2 h₀
  · intro v _ hv
    by_cases hv' : x v = 0
    · rw [hv',mul_zero]
    have hm := hmax v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv'⟩)
    rw [columns,of_apply,longest d v.val u hm,if_neg (fun e => hv (Subtype.ext e.symm)),zero_mul]
  · simp

#print axioms Mat
#print axioms word
#print axioms word_append
#print axioms word_reverse
#print axioms word_scale
#print axioms words
#print axioms mem_words
#print axioms Tree
#print axioms root
#print axioms tree_inhabited
#print axioms step
#print axioms step_hermitian
#print axioms step_trace
#print axioms longest
#print axioms columns
#print axioms columns_invertible
end ADM.Quantum.LieCompress
