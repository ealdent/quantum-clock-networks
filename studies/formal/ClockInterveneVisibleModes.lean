import Formal.ClockInterveneEntryGap

/-! Four arbitrary finite spectra, with degeneracies. Use different
coordinates for the two preparations and the two physical laboratories.
All comparisons concern ordinary density matrices. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

variable {A B C D : Type}

abbrev Lab (A B C D : Type) := (A × C) × B × D
def order : Lab A B C D ≃ (A × B) × (C × D) where
  toFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  invFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def arrange (ρ : Table ((A × B) × C × D)) : Table (Lab A B C D) :=
  fun i j => ρ (order i) (order j)

theorem arrange_state [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    {ρ : Table ((A × B) × C × D)} (s : State ρ) : State (arrange ρ) := by
  refine ⟨?_,lift_pos s.gram order⟩
  exact (Fintype.sum_equiv order _ _ fun _ => rfl).trans s.one

structure Laws (A B C D : Type) where
  h : A → ℝ
  k : B → ℝ
  l : C → ℝ
  m : D → ℝ

namespace Laws
variable (J : Laws A B C D)
def firstSite := sumLaw J.h J.l
def secondSite := sumLaw J.k J.m
def clocks := sumLaw J.h J.k
def meters := sumLaw J.l J.m
def sameLocal (x y : Lab A B C D) :=
  J.firstSite x.1 = J.firstSite y.1 ∧ J.secondSite x.2 = J.secondSite y.2

theorem total {x y : Lab A B C D} (e : J.sameLocal x y) :
    J.clocks (order x).1 + J.meters (order x).2 =
      J.clocks (order y).1 + J.meters (order y).2 := by
  simp only [sameLocal,firstSite,secondSite,sumLaw] at e
  simp only [clocks,meters,order,Equiv.coe_fn_mk,sumLaw]
  linarith [e.1,e.2]

/-- A nonzero entry connecting different clock energies with an
exact local compensation at *each* observer. -/
def transition (ρ : Table (A × B)) (τ : Table (C × D)) (x y : Lab A B C D) :=
  J.sameLocal x y ∧ J.clocks (order x).1 ≠ J.clocks (order y).1 ∧
  ρ (order x).1 (order y).1 ≠ 0 ∧ τ (order x).2 (order y).2 ≠ 0

def active (ρ : Table (A × B)) (τ : Table (C × D)) :=
  ∃ x y, J.transition ρ τ x y

/-- With no such entry, independently removing the two sources'
energy coherence preserves every locally accessible matrix element. -/
theorem invisible {ρ : Table (A × B)} {τ : Table (C × D)} (n : ¬ J.active ρ τ)
    {x y : Lab A B C D} (e : J.sameLocal x y) :
    arrange (tensor (cut J.clocks ρ) (cut J.meters τ)) x y =
    arrange (tensor ρ τ) x y := by
  by_cases h : J.clocks (order x).1 = J.clocks (order y).1
  · have k : J.meters (order x).2 = J.meters (order y).2 := by linarith [J.total e]
    simp only [arrange,tensor,withProgram,cut,h,k,if_true]
  by_cases w : ρ (order x).1 (order y).1 = 0
  · simp only [arrange,tensor,withProgram,cut,w,ite_self,zero_mul]
  have k : τ (order x).2 (order y).2 = 0 := by
    by_contra f
    exact n ⟨x,y,e,h,w,f⟩
  simp only [arrange,tensor,withProgram,cut,k,ite_self,mul_zero]

end Laws

end ClockNetwork.Intervene.Visibility
