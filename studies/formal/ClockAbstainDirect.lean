import Formal.ClockAbstainUpper

/-!
Real diagonal weights and conjugate exchange coefficients
define a direct sum of two-dimensional effects. Bound each
cross term by the weighted arithmetic mean of the adjacent
populations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Abstain
open Readout Resonance Register Offset Apparatus Grouped

open ExchangeRead BinaryStates BinarySign EnergyShell Selection Witness Real
open Frozen (pop)
open scoped ComplexConjugate
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {T : Operator Z} {U : Bool → Operator Z}
variable {M : Operator (Z × Z)} {V : Bool → Operator (Z × Z)} {x y : Z × Z}

variable {d : Z × Z → ℝ} {z : Z × Z → ℂ}

def paired (d : Z × Z → ℝ) (z : Z × Z → ℂ) : Operator (Z × Z) where
  toFun v x := (d x:ℂ) * v x + z x * v x.swap
  map_add' _ _ := by funext; simp only [Pi.add_apply];ring
  map_smul' _ _ := by funext; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply];ring

def Fit (d : Z × Z → ℝ) (z : Z × Z → ℂ) :=
  (∀ x, d x.swap = d x) ∧ (∀ x, conj (z x.swap) = z x) ∧
    (∀ x, ‖z x‖ ≤ d x) ∧ (∀ x, d x + ‖z x‖ ≤ 1)

theorem hermitian (p : ∀ x, conj (z x.swap) = z x) (d : Z × Z → ℝ) :
    SymmetricOp (paired d z) := by
  intro u v
  have e : ∑ x, conj (u x) * (z x * v x.swap) =
      ∑ x, conj (z x * u x.swap) * v x := by
    apply Fintype.sum_equiv (Equiv.prodComm Z Z)
    intro x
    change _ = conj (z x.swap * u x.swap.swap) * v x.swap
    rw [map_mul,p,Prod.swap_swap];ring
  simp only [dot,paired,LinearMap.coe_mk,AddHom.coe_mk,mul_add,map_add,add_mul,sum_add_distrib,e]
  congr 1
  exact sum_congr rfl fun _ _ => by rw [map_mul,Complex.conj_ofReal];ring

theorem weighted (b : ∀ x, d x.swap = d x) (g : ∀ x, ‖z x‖ ≤ d x) (u : Z × Z → ℂ) :
    0 ≤ mean (paired d z) u := by
  let q := fun x => d x * ‖u x‖^2
  have e : (∑ x : Z × Z, q x.swap) = ∑ x, q x := Equiv.sum_comp (Equiv.prodComm Z Z) q
  have r : 0 ≤ ∑ x, (q x + q x.swap + 2 * (conj (u x) * (z x * u x.swap)).re) := by
    apply sum_nonneg
    intro x _
    have k : -(conj (u x) * (z x * u x.swap)).re ≤ ‖u x‖ * (d x * ‖u x.swap‖) := by
      rw [← Complex.neg_re]
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_neg,norm_mul,Complex.norm_conj,norm_mul]
      gcongr;exact g _
    have v := mul_nonneg ((norm_nonneg _).trans (g x)) (sq_nonneg (‖u x‖ - ‖u x.swap‖))
    dsimp only [q]
    rw [b]
    linarith only [v,k]
  have a : mean (paired d z) u = ∑ x, (q x + (conj (u x) * (z x * u x.swap)).re) := by
    rw [mean,dot,Complex.re_sum]
    apply sum_congr rfl
    intro x _
    change (conj (u x) * ((d x:ℂ) * u x + _)).re = _
    rw [mul_add,Complex.add_re,mul_left_comm,← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq,Complex.re_ofReal_mul,Complex.ofReal_re]
  rw [a,sum_add_distrib]
  rw [sum_add_distrib,sum_add_distrib,e,← mul_sum] at r
  linarith

theorem effect (b : Fit d z) : Effect (paired d z) := by
  obtain ⟨a,r,g,h⟩ := b
  refine ⟨hermitian r d,weighted a g,fun u => ?_⟩
  have k : 1 - paired d z = paired (fun x => 1 - d x) (fun x => -z x) := by
    apply LinearMap.ext;intro v;funext x
    change v x - ((d x:ℂ) * v x + z x * v x.swap) =
      ((1-d x:ℝ):ℂ)*v x + -z x * v x.swap
    push_cast;ring
  have p : 0 ≤ mean (1 - paired d z) u := by
    rw [k]
    apply weighted (fun x => by rw [a]) _ u
    intro x;rw [norm_neg];linarith [h x]
  rw [mean,LinearMap.sub_apply,Module.End.one_apply,dot_sub_r,dot_self,Complex.sub_re,
    Complex.ofReal_re] at p
  exact sub_nonneg.mp p

end ClockNetwork.Abstain
