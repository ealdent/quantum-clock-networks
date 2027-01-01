import SplitCompile
import SplitReduce

/-! # Ordinary coordinate derivatives and the canonical symplectic form -/
noncomputable section
namespace ADM.Split
open SplitLimit SplitWick Finset
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {ι α κ A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}

def tangent (x v : ι → ℝ) (l : List ι) :=
  slots l fun a r => v a * mono x r

@[simp] theorem mono_cons (x : ι → ℝ) (a : ι) (l : List ι) :
    mono x (a::l) = x a * mono x l := by simp [mono]

@[simp] theorem mono_append (x : ι → ℝ) (l m : List ι) :
    mono x (l++m) = mono x l * mono x m := by simp [mono]

theorem tangent_cons (x v : ι → ℝ) (a : ι) (l : List ι) :
    tangent x v (a::l) = v a * mono x l + x a * tangent x v l := by
  rw [tangent,slots_cons,tangent,← slots_mul_left]
  congr 1
  apply slots_congr
  intro b r _
  rw [mono_cons,mul_left_comm]

theorem mono_derivative (x v : ι → ℝ) (l : List ι) :
    HasDerivAt (fun t : ℝ => mono (fun b => x b + t * v b) l) (tangent x v l) 0 := by
  induction l with
  | nil => simpa [mono,tangent] using hasDerivAt_const (0:ℝ) (1:ℝ)
  | cons a l ih =>
    have h : HasDerivAt (fun t : ℝ => x a + t*v a) (v a) 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (v a)).const_add (x a)
    simpa [tangent_cons] using h.mul ih

def hit [DecidableEq ι] (a : ι) (b : ι) : ℝ := if b = a then 1 else 0

theorem coord_block [DecidableEq κ] (P : Chart n κ) (a : Addr n κ) (x : Config n κ) :
    coord P.eval a x = ∑ i ∈ P.terms, P.c i * tangent x (hit a) (P.w i) := by
  apply HasDerivAt.deriv
  exact HasDerivAt.fun_sum (A:=fun i t => P.c i * mono (fun b => x b + t * hit a b) (P.w i))
    (fun i _ => (mono_derivative x (hit a) (P.w i)).const_mul (P.c i))

def symp [DecidableEq κ] (n : ℕ) (a b : Addr n κ) : ℝ :=
  if a.1 = b.1 ∧ a.2.1 = b.2.1 then
    if a.2.2 = b.2.2 then 0 else if a.2.2 then -(count n) else count n
  else 0

theorem symp_eq [Fintype κ] [DecidableEq κ] (a b : Addr n κ) :
    symp n a b = count n * ∑ s : Site n, ∑ j : κ,
     (hit (s,j,false) a * hit (s,j,true) b - hit (s,j,true) a * hit (s,j,false) b) := by
  rcases a with ⟨x,i,_|_⟩ <;> rcases b with ⟨y,j,_|_⟩ <;>
    simp [symp,hit,ite_and]
  split_ifs <;> simp

variable [DecidableEq κ]
theorem from_C {F : Family (Addr n κ) A} {t : ℝ} (hc : F.C = Grid.C t)
    (ht : 2*t^2 = count n) : CCR (symp n) F := by
  intro a b
  rw [hc]
  rcases a with ⟨x,i,_|_⟩ <;> rcases b with ⟨y,j,_|_⟩ <;>
    simp only [Grid.C,symp,@eq_comm _ y x,@eq_comm _ j i] <;> split <;> simp [←ht] <;> ring

#print axioms mono_cons
#print axioms mono_append
#print axioms tangent_cons
#print axioms mono_derivative
#print axioms coord_block
#print axioms symp_eq
#print axioms from_C

end ADM.Split
