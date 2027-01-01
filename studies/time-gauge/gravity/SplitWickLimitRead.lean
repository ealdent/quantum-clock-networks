import SplitWickLimitFrame
import SplitWickMatrix

/-! # Only occupied external modes contribute to an individual matrix element -/
noncomputable section
namespace ADM.SplitWick.Wave
open Grid Finsupp MvPolynomial
open scoped ComplexConjugate
set_option maxHeartbeats 750000
variable {α β κ I : Type}

/-- A finite set of waves containing the support of an occupation. -/
def Covers (T : Finset β) (n : (β × κ) →₀ ℕ) : Prop :=
  ∀ k, k ∉ T → ∀ i, n (k,i) = 0

theorem Covers.mono {T : Finset β} {n m : (β × κ) →₀ ℕ} (h : Covers T n) (hm : m ≤ n) :
    Covers T m := fun k hk i => Nat.eq_zero_of_le_zero ((hm (k,i)).trans_eq (h k hk i))

theorem finite_cover [DecidableEq β] (n m : (β × κ) →₀ ℕ) :
    ∃ T : Finset β, Covers T n ∧ Covers T m := by
  refine ⟨n.support.image Prod.fst ∪ m.support.image Prod.fst,?_,?_⟩
  · intro k hk i
    exact Finsupp.notMem_support_iff.mp (fun hi => hk
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(k,i),hi,rfl⟩)))
  intro k hk i
  exact Finsupp.notMem_support_iff.mp (fun hi => hk
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(k,i),hi,rfl⟩)))

def prepend (s : ℝ) (a : Label β κ) (U : Op β κ) : Op β κ :=
  raise s a * U + U * lower s a

theorem prepend_number (s : ℝ) (a : Label β κ) (U : Op β κ) (n m : (β × κ) →₀ ℕ) :
    gram (number n) (prepend s a U (number m)) =
      raiseCoeff s a * ((n (mode a):ℂ) * gram (number (n - single (mode a) 1)) (U (number m))) +
      lowerCoeff s a * ((m (mode a):ℂ) * gram (number n) (U (number (m - single (mode a) 1)))) := by
  rw [prepend,LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply,raise_apply,
    lower_apply,map_smul,gram_add_right,gram_smul_right,gram_smul_right,←gram_lower,
    partial_number,partial_number,gram_smul_left,map_smul,gram_smul_right,map_natCast]

theorem gram_sum (J : Finset I) (d : I → ℂ) (U : I → Op β κ) (f g : Poly β κ) :
    gram f ((∑ i ∈ J, d i • U i) g) =
      ∑ i ∈ J, d i * gram f (U i g) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [gram]
  | @insert i J hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,LinearMap.add_apply,
      LinearMap.smul_apply,gram_add_right,gram_smul_right,ih]

theorem read_sum (J : Finset I) (d : I → ℂ) (P : I → BiPoly (β × κ))
    (n m : (β × κ) →₀ ℕ) (K : BiPoly (β × κ)) :
    Grid.read n m ((∑ i ∈ J, d i • P i) * K) =
      ∑ i ∈ J, d i * Grid.read n m (P i * K) := by
  simp only [Finset.sum_mul,smul_mul_assoc,Grid.read,coeff_sum,coeff_smul,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

namespace Frame
variable [DecidableEq α] (F : Frame α β)

def line (T : Finset β) (a : Label α κ) : BiPoly (β × κ) :=
  ∑ k ∈ T, (F.E a.1 k:ℂ) • symbol F.s (k,a.2)

def polynomial (T : Finset β) (l : List (Label α κ)) : BiPoly (β × κ) :=
  (l.map (F.line T)).prod

variable [DecidableEq β] [DecidableEq κ]

theorem normal (a : Label α κ) (l : List (Label α κ)) :
    (F.family κ).W (a::l) =
      ∑ k ∈ F.modes, (F.E a.1 k:ℂ) • prepend F.s (k,a.2) ((F.family κ).W l) := by
  rw [(F.split κ).wick_head]
  change F.lift (raise F.s) a * _ + _ * F.lift (lower F.s) a = _
  rw [lift,lift,Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [prepend,smul_add,mul_smul_comm,smul_mul_assoc]

theorem restricted (T : Finset β) (hT : T ⊆ F.modes)
    (a : Label α κ) (l : List (Label α κ)) (n m : (β × κ) →₀ ℕ)
    (hn : Covers T n) (hm : Covers T m) :
    gram (number n) ((F.family κ).W (a::l) (number m)) =
      ∑ k ∈ T, (F.E a.1 k:ℂ) *
        gram (number n) (prepend F.s (k,a.2) ((F.family κ).W l) (number m)) := by
  rw [F.normal,gram_sum]
  symm
  apply Finset.sum_subset hT
  intro k _ hk
  rw [prepend_number]
  simp [mode,hn k hk,hm k hk]

theorem read_polynomial (T : Finset β) (hT : T ⊆ F.modes)
    (l : List (Label α κ)) (n m : (β × κ) →₀ ℕ)
    (hn : Covers T n) (hm : Covers T m)
    (S : Finset ((β × κ) →₀ ℕ)) (hS : ∀ k ≤ n, k ∈ S) :
    gram (number n) ((F.family κ).W l (number m)) =
      Grid.read n m (F.polynomial T l * kernel S) := by
  induction l generalizing n m with
  | nil =>
    rw [Family.W_nil,Module.End.one_apply,polynomial,List.map_nil,List.prod_nil,one_mul,
      read_kernel _ _ _ (hS n le_rfl)]
  | cons a l ih =>
    rw [F.restricted T hT a l n m hn hm,polynomial,List.map_cons,List.prod_cons,mul_assoc,line,
      read_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [prepend_number,ih _ m (hn.mono tsub_le_self) hm (fun j hj => hS j (hj.trans tsub_le_self)),
      ih n _ hn (hm.mono tsub_le_self) hS,symbol,add_mul,smul_mul_assoc,smul_mul_assoc,
      read_add,read_smul,read_smul,read_left,read_right]
    rfl

#print axioms normal
#print axioms restricted
#print axioms read_polynomial
end Frame

#print axioms Covers.mono
#print axioms finite_cover
#print axioms prepend_number
#print axioms gram_sum
#print axioms read_sum
end ADM.SplitWick.Wave
