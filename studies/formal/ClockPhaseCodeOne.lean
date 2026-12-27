import Formal.ClockPhaseCodeHeavy

/-!
Retaining just one specified mass uses one extra real
coordinate. With injective time lists, the protected mass is
preserved exactly in both directions.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCode
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
variable {a ε z : ℝ} {r : Fin 28 → ℝ}
open Onset Onset.Past FiniteDial
variable {p t : ℝ}

theorem one (h : a ≠ 0) (v : 0 < p) (q : p < 1/28) (o : z ≤ t) :
    ∃ (Y : Type) (_ : Fintype Y) (R : Rule levels a Y) (k : Y),
      Fintype.card Y ≤ 746 ∧ Function.Injective R.time ∧
      R.time k = t ∧ R.prob k = p ∧ ∀ j, j ≠ k → R.time j < z := by
  obtain ⟨A,f,S,l,_,d,_,b,g,e,_⟩ := heavy h v q o
  let τ : Unit → ℝ := fun _ => t
  obtain ⟨Y,m,r,u,i,w,c,y,n,x⟩ := Onset.compress (gap a) τ S.time S.prob
    (fun j => (S.positive j).le) S.total
  obtain ⟨k,a',_⟩ := protect x i S.positive () (l 0) b
  change r k = t at a'
  refine ⟨Y,m,⟨r,u,c,y,restore S x⟩,k,?_,i,a',?_,?_⟩
  · rw [FiniteDial.count,Fintype.card_unit] at n
    exact n
  · have j := congrFun (congrArg Prod.snd x) ()
    simp only [Prod.snd_sum,Prod.smul_snd,sum_apply,Pi.smul_apply,smul_eq_mul,
      features,τ,mul_ite,mul_one,mul_zero] at j
    rw [sum_eq_single_of_mem k (mem_univ _) (fun l _ d => if_neg
      (fun m => d (i (m.trans a'.symm)))),if_pos a',
      sum_eq_single_of_mem (l 0) (mem_univ _) (fun j _ f => if_neg
      (fun m => f (d (m.trans b.symm)))),if_pos b,g] at j
    exact j
  intro j l'
  obtain ⟨a,y⟩ := w j
  have n : a ≠ l 0 := fun d => l' (i (y.symm.trans ((congrArg S.time d).trans (b.trans a'.symm))))
  exact y.ge.trans_lt (e a n)

end ClockNetwork.PhaseCode
