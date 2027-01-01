import LieCompressBracket
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # The only constraints on a finite list of Lie moments are formal relations -/
noncomputable section
namespace ADM.Quantum.LieCompress
open Matrix
open scoped BigOperators Matrix ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2500

open Finsupp (linearCombination)
open LinearMap (ker mem_ker)
variable {ι E I : Type}

private theorem factor_ker {X Y Z : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    (A : X →ₗ[ℂ] Y) (B : X →ₗ[ℂ] Z) (h : ker A ≤ ker B) :
    ∃ L : Y →ₗ[ℂ] Z, ∀ x, L (A x) = B x := by
  obtain ⟨r,hr⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨L,hL⟩ := (B.comp r).exists_extend
  refine ⟨L,?_⟩
  intro x
  have he : L (A x) = B (r (A.rangeRestrict x)) :=
    LinearMap.congr_fun hL (A.rangeRestrict x)
  rw [he,← sub_eq_zero,← map_sub]
  apply mem_ker.mp
  apply h
  rw [mem_ker,map_sub,sub_eq_zero]
  exact congrArg Subtype.val (LinearMap.congr_fun hr (A.rangeRestrict x))

/-- A formal ordered word. The empty word never occurs in a Lie monomial. -/
def basis : List ι → List ι →₀ ℂ
  | [] => 0
  | i::w => Finsupp.single (i::w) 1

/-- The second label chooses the word polynomial or its formal adjoint. -/
def symbol (S : Set (Bracket ι)) (q : S × Bool) : List ι →₀ ℂ :=
  q.1.val.expand (fun w => if q.2 then basis w.reverse else basis w)

def value (S : Set (Bracket ι)) (T : Bracket ι → Mat E) (q : S × Bool) :=
  if q.2 then (T q.1.val)ᴴ else T q.1.val

/-- Any finite complex linear relation between the formal signed word
expansions and their adjoints must hold between the requested matrices. -/
def Compatible (S : Set (Bracket ι)) (T : Bracket ι → Mat E) : Prop :=
  ker (linearCombination ℂ (symbol S)) ≤ ker (linearCombination ℂ (value S T))

variable {S : Set (Bracket ι)} {T : Bracket ι → Mat E}

theorem Compatible.extend (h : Compatible S T) :
    ∃ F : List ι → Mat E, RealData F ∧ ∀ q ∈ S, q.expand F = T q := by
  obtain ⟨L,hL⟩ := factor_ker (linearCombination ℂ (symbol S)) (linearCombination ℂ (value S T)) h
  have hu (q : S × Bool) : L (symbol S q) = value S T q := by
    simpa using hL (Finsupp.single q 1)
  let F := fun w : List ι => L (basis w)
  refine ⟨fun w => (1/2:ℝ) • (F w + (F w.reverse)ᴴ),⟨?_,?_⟩,?_⟩
  · simp [F,basis]
  · intro w
    rw [List.reverse_reverse,conjTranspose_smul,star_trivial,conjTranspose_add,
      conjTranspose_conjTranspose,add_comm]
  intro q hq
  have h₁ : q.expand F = T q := by
    rw [show F = (fun w => L (basis w)) from rfl,q.expand_map L (map_sub L) basis]
    exact hu (⟨q,hq⟩,false)
  have h₂ : q.expand (fun w => F w.reverse) = (T q)ᴴ := by
    unfold F
    rw [q.expand_map L (map_sub L) (fun w => basis w.reverse)]
    exact hu (⟨q,hq⟩,true)
  rw [q.expand_map (fun a : Mat E => (1/2:ℝ) • a) (smul_sub _) (fun w => F w + (F w.reverse)ᴴ),
    q.expand_add,q.expand_map (fun a : Mat E => aᴴ) conjTranspose_sub (fun w => F w.reverse),
    h₁,h₂,conjTranspose_conjTranspose,← two_smul ℝ,smul_smul]
  norm_num

theorem RealData.compatible {F : List ι → Mat E} (hF : RealData F)
    (h : ∀ q ∈ S, q.expand F = T q) : Compatible S T := by
  let L := linearCombination ℂ F
  have hL (w : List ι) : L (basis w) = F w := by
    cases w <;> simp [L,basis,hF.empty]
  have he : value S T = L ∘ symbol S := by
    funext p
    rcases p with ⟨⟨q,hq⟩,b⟩
    unfold Function.comp value symbol
    rw [← q.expand_map L (map_sub L)]
    cases b
    · simp only [Bool.false_eq_true,if_false,hL,h q hq]
    simp only [if_true,hL,hF.reverse]
    rw [q.expand_map (fun a : Mat E => aᴴ) conjTranspose_sub F,h q hq]
  unfold Compatible
  rw [he,Finsupp.linearCombination_linear_comp]
  exact fun x hx => mem_ker.mpr (by rw [LinearMap.comp_apply,mem_ker.mp hx,map_zero])

theorem compatible_compression [Fintype I] [DecidableEq I] {A : ι → Mat I}
    (hA : ∀ i, (A i).IsHermitian) (V : Matrix I E ℂ)
    (h : ∀ q ∈ S, compress V (q.eval A) = T q) : Compatible S T := by
  classical
  let F := fun w : List ι => if w = [] then 0 else compress V (word A w)
  have hF : RealData F := by
    constructor
    · simp [F]
    intro w
    by_cases hw : w = []
    · simp [F,hw]
    simp only [F,List.reverse_eq_nil_iff,hw,if_false,word_reverse hA,compress,conjTranspose_mul,
      conjTranspose_conjTranspose,Matrix.mul_assoc]
  apply hF.compatible
  intro q hq
  rw [← h q hq,← q.compression]
  apply q.expand_eq
  intro w hw
  have hn : w ≠ [] := fun e => q.positive.ne (by rw [← hw,e];rfl)
  simp [F,hn]

#print axioms basis
#print axioms symbol
#print axioms value
#print axioms Compatible
#print axioms Compatible.extend
#print axioms RealData.compatible
#print axioms compatible_compression
end ADM.Quantum.LieCompress
