import SplitLimitFinite
import SplitWickPair
import SplitWickGrid

/-! # Finite sums of labelled Wick words and real symbols -/
noncomputable section
namespace ADM.Split
open SplitLimit SplitWick Finset
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {ι α κ A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}

/-- A finite real linear combination of words. Equal labels may occupy
different slots, and different indices may carry equal words. -/
structure Block (ι : Type) where
  Idx : Type
  terms : Finset Idx
  c : Idx → ℝ
  w : Idx → List ι

def mono (x : ι → ℝ) (l : List ι) := (l.map x).prod

namespace Block
variable (P Q : Block ι) (a : ℝ)

def eval (x : ι → ℝ) := ∑ i ∈ P.terms, P.c i * mono x (P.w i)
def wick (F : Family ι A) := ∑ i ∈ P.terms, (P.c i : ℂ) • F.W (P.w i)
def All (R : List ι → Prop) := ∀ i ∈ P.terms, R (P.w i)
def Degree (d : ℕ) := P.All fun l => l.length ≤ d

def atom (a : ℝ) (l : List ι) : Block ι := ⟨Unit,{()},fun _ => a,fun _ => l⟩
def scale (P : Block ι) (a : ℝ) : Block ι := { P with c := fun i => a * P.c i }
def plus : Block ι :=
  ⟨P.Idx ⊕ Q.Idx,P.terms.disjSum Q.terms,Sum.elim P.c Q.c,Sum.elim P.w Q.w⟩

def collect (S : Finset α) (f : α → Block ι) : Block ι :=
  ⟨Σ i, (f i).Idx, S.sigma (fun i => (f i).terms),
    fun i => (f i.1).c i.2, fun i => (f i.1).w i.2⟩

def prod : Block ι :=
  ⟨P.Idx × Q.Idx,P.terms ×ˢ Q.terms,fun i => P.c i.1 * Q.c i.2,
    fun i => P.w i.1 ++ Q.w i.2⟩

variable (x : ι → ℝ) (F : Family ι A) (l : List ι) (S : Finset α) (f : α → Block ι)

@[simp] theorem eval_atom : (atom a l).eval x = a * mono x l := by simp [eval,atom]
@[simp] theorem wick_atom : (atom a l).wick F = (a:ℂ) • F.W l := by simp [wick,atom]
@[simp] theorem eval_scale : (P.scale a).eval x = a * P.eval x := by
  simp [eval,scale,Finset.mul_sum,mul_assoc]
@[simp] theorem wick_scale : (P.scale a).wick F = (a:ℂ) • P.wick F := by
  simp [wick,scale,Finset.smul_sum,mul_smul]

@[simp] theorem eval_plus : (P.plus Q).eval x = P.eval x + Q.eval x := by
  simp [eval,plus,Finset.sum_disjSum]
@[simp] theorem wick_plus : (P.plus Q).wick F = P.wick F + Q.wick F := by
  simp [wick,plus,Finset.sum_disjSum]

@[simp] theorem eval_collect : (collect S f).eval x = ∑ i ∈ S, (f i).eval x := by
  simp only [eval,collect,Finset.sum_sigma]
@[simp] theorem wick_collect : (collect S f).wick F = ∑ i ∈ S, (f i).wick F := by
  simp only [wick,collect,Finset.sum_sigma]

@[simp] theorem eval_prod : (P.prod Q).eval x = P.eval x * Q.eval x := by
  simp only [eval,prod,Finset.sum_product,Finset.sum_mul,Finset.mul_sum,mono,
    List.map_append,List.prod_append]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
end Block

#print axioms Block.eval_atom
#print axioms Block.wick_atom
#print axioms Block.eval_scale
#print axioms Block.wick_scale
#print axioms Block.eval_plus
#print axioms Block.wick_plus
#print axioms Block.eval_collect
#print axioms Block.wick_collect
#print axioms Block.eval_prod

end ADM.Split
