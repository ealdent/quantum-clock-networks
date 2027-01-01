import TorusOsgoodLadder
import TorusOsgoodLow

/-! # Exact first and ordered second occupation moments of symbol multipliers -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick (Fock basis)
open AntiWick.Infinite (analyze law plane density coeff mode)
open Bargmann (mono)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 650000
variable {κ : Type}

open AntiWick.Infinite (factorials)
variable [Fintype κ] [DecidableEq κ]

open AntiWick.Infinite (operator_inner analyze_basis mode_ae resolution_sq)


def bands (S : Finset κ) : Bands (Row κ) where
  low := countOn S
  high := countOn Sᶜ

theorem bands_number (S : Finset κ) (r : Row κ) : (bands S).number r = r.1.card := by
  rw [← count_full]
  exact Finset.sum_add_sum_compl S (fun i => r.1.count i)

def overlap (F G : Symbol2 κ) (x y : Fock κ) (r : Row κ) : ℂ :=
  ⟪F.env.level r x,G.env.level r y⟫_ℂ

omit [Fintype κ] in
theorem step_inner (i : κ) (μ : Multiset κ) (x y : ℂ) :
    ⟪(step i μ:ℂ)*x,(step i μ:ℂ)*y⟫_ℂ = ((μ.count i:ℂ)+1)*⟪x,y⟫_ℂ := by
  rw [RCLike.inner_apply',RCLike.inner_apply',map_mul,Complex.conj_ofReal,← step_sq i μ]
  ring

theorem first_spectrum (S : Finset κ) (F G : Symbol2 κ) (x y : Fock κ) :
    HasSum (fun r => (countOn S r : ℂ) * overlap F G x y r)
      (∑ i ∈ S, ⟪(F.grad i).mult x,(G.grad i).mult y⟫_ℂ) := by
  refine count_first S _ _ fun i _ => ?_
  refine (gauss_sum ((F.grad i).mult x) ((G.grad i).mult y)).congr_fun fun r => ?_
  change _ = ⟪(F.grad i).level r x,(G.grad i).level r y⟫_ℂ
  rw [F.one,G.one,step_inner]
  rfl

theorem second_spectrum (S : Finset κ) (F G : Symbol2 κ) (x y : Fock κ) :
    HasSum (fun r => (↑(countOn S r) * ((countOn S r : ℂ)-1)) * overlap F G x y r)
      (∑ i ∈ S, ∑ j ∈ S, ⟪(F.hess i j).mult x,(G.hess i j).mult y⟫_ℂ) := by
  refine count_second S _ _ fun i _ j _ => ?_
  refine (gauss_sum ((F.hess i j).mult x) ((G.hess i j).mult y)).congr_fun fun r => ?_
  change _ = ⟪(F.hess i j).level r x,(G.hess i j).level r y⟫_ℂ
  rw [F.two,G.two,step_inner,step_inner,mul_assoc]
  rfl

#print axioms first_spectrum
#print axioms second_spectrum
end ADM.Quantum.Osgood
