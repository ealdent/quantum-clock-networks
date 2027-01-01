import ClockFlow.FluxDark
import ClockFlow.FluxTriangle

/-! A single three-level example with no intervening-channel
explanation of the skew but an exact stationary joint realization. -/
noncomputable section
namespace ClockFlow.Flux.Record.Example
open Matrix Finset
open scoped ComplexOrder

def p : Three → ℝ := ![4/20,7/20,9/20]
def E : Three → ℝ := ![0,-1,5]
def A := area p E
def g : Three → ℝ := ![0,-3/10,13/10]
def R := residual A g
def W := state p R

theorem last (a b c : ℝ) : (![a,b,c] : Three → ℝ) 2 = c := rfl

theorem prob (i : Three) : 0 ≤ p i := by fin_cases i <;> norm_num [p]
theorem norm : ∑ i, p i = 1 := by rw [Fin.sum_univ_three]; norm_num [p,last]
theorem oriented : curl A 0 1 2 = 1 := by norm_num [A,area,p,E,curl,last]
theorem fits_budget : Budget (fun i => 2*p i) R := by
  intro i
  fin_cases i <;> rw [Fin.sum_univ_three] <;> norm_num [R,residual,g,A,area,p,E,last]

theorem exact_state : Coupling p W ∧ trace W = 1 ∧ Conserves W ∧ Fits W A := by
  have sk : Skew A := area_skew p E
  have s := residual_skew sk g
  have h : Coupling p W := coupled s fits_budget
  refine ⟨h,h.normal norm,conserve _ _,?_⟩
  intro B C k
  rw [read_exchange h.pos.isHermitian (difference p s) k.1.herm k.2.1.herm]
  unfold W R
  rw [recover p s,same_flux g A k]

theorem no_channel (T : Response Box) :
    ¬ ∀ B C, Pair B C → net (weight p) T B C = imbalance W B C := by
  intro h
  have f : Flat A := matched_flat prob (E := E) (T := T)
    (fun B C k => (h B C k).trans (exact_state.2.2.2 B C k))
  have t := f 0 1 2
  rw [oriented] at t
  exact one_ne_zero t

theorem largest_scale (t : ℝ) :
    (∃ V, Coupling p V ∧ Fits V (scale t A)) ↔ |t| ≤ 1 := by
  have sk : Skew (scale t A) := scaled_skew (area_skew p E) t
  rw [characterization (A := scale t A) sk,three_test sk prob,
    show curl (scale t A) 0 1 2 = t by norm_num [curl,scale,A,area,p,E,last]; ring]
  norm_num [Capacity,p,last]
  intro h
  refine ⟨?_,?_,?_⟩ <;> linarith

end ClockFlow.Flux.Record.Example
