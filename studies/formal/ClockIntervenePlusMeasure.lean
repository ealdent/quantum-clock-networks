import Formal.ClockIntervenePlusProjection

/-! Probability of the two local checks passing. Compute the unnormalized state without accessing or copying the source. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
namespace Filter
open scoped Classical
variable {I : Type}
variable [Fintype I]

def yes (I A : Type) [Fintype I] : Table (I × A) := tensor (plus I) diagOne

theorem identity_pos (A : Type) [Fintype A] : Positive (diagOne : Table A) := by
  refine ⟨A,inferInstance,diagOne,?_⟩
  intro i j
  simp [diagOne]

theorem allowed [Nonempty I] [Fintype A] : Binary (yes I A) := by
  have g : diagOne - yes I A = tensor (diagOne - plus I) (diagOne : Table A) := by
    funext x y
    simp only [yes,tensor,withProgram,Pi.sub_apply,sub_mul]
    by_cases k : x.1 = y.1 <;> simp [diagOne,Prod.ext_iff,k]
  refine ⟨times_pos (lift_pos binary.yes Prod.fst) (lift_pos (identity_pos _) Prod.snd),?_⟩
  rw [g]
  exact times_pos (lift_pos binary.no Prod.fst) (lift_pos (identity_pos _) Prod.snd)

theorem respects (L : A → ℝ) : Invariant (fun x => L x.2) (yes I A) := by
  intro i j h
  have ne : i.2 ≠ j.2 := fun e => h (congrArg L e)
  simp [yes,tensor,withProgram,diagOne,ne]

/-- Matrix on the other system after the projection, before normalization. -/
def reduced (r : Table (I × A)) (a b : A) :=
  (Fintype.card I : ℂ)⁻¹ * ∑ i, ∑ j, r (i,a) (j,b)

def kept (r : Table (I × A)) := tensor (plus I) (reduced r)

def applyBoth (r : Table (Question m × A)) (x y : Question m × A) :=
  ∑ i : Question m, ∑ j : Question m, r (i,x.2) (j,y.2) *
    (probe (Fin m) i.1 x.1.1 true * probe (Fin m) i.2 x.1.2 true) *
    conj (probe (Fin m) j.1 y.1.1 true * probe (Fin m) j.2 y.1.2 true)

theorem two_tests (r : Table (Question m × A)) : applyBoth r = kept r := by
  funext x y
  have h (i j : Question m) :
      probe (Fin m) i.1 j.1 true * probe (Fin m) i.2 j.2 true =
        (Fintype.card (Question m):ℂ)⁻¹ := by
    exact congrFun (congrFun (pair m) i) j
  simp only [applyBoth,h,kept,tensor,withProgram,plus,reduced,map_inv₀,map_natCast,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem preserves {r : Table (I × A)} {L : A → ℝ}
    (v : Invariant (fun x => L x.2) r) : Invariant L (reduced r) := by
  intro x y h
  simp only [reduced,v (_,x) (_,y) h,sum_const_zero,mul_zero]

theorem positive {r : Table (I × A)} (h : Positive r) : Positive (reduced r) := by
  obtain ⟨D,a,f,g⟩ := h
  refine ⟨D,a,fun x d => amp I * ∑ i, f (i,x) d,?_⟩
  intro x y
  have b (d : D) : (amp I * ∑ i, f (i,x) d) * conj (amp I * ∑ i, f (i,y) d) =
      (Fintype.card I:ℂ)⁻¹ * ((∑ i, f (i,x) d) * conj (∑ i, f (i,y) d)) := by
    rw [map_mul,mul_mul_mul_comm,norm_amp]
  simp only [reduced,b,← mul_sum,map_sum,sum_mul,g]
  congr 1
  rw [sum_comm (s := (univ : Finset D))]
  exact sum_congr rfl fun _ _ => by rw [sum_comm]; simp only [mul_sum]
end Filter
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
