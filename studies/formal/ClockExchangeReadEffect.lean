import Formal.ClockExchangeReadSigns

/-!
A direct sum of signed imaginary swaps is Hermitian and
contractive. Adding the identity and dividing by two
gives a valid binary effect, including a fair coin on
all uninformative pairs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ExchangeRead
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

def exchangeOp (H F : Z → ℝ) (s : ℝ) : Operator (Z × Z) where
  toFun v p := coeff H F s p * v p.swap
  map_add' _ _ := by funext p;exact mul_add ..
  map_smul' _ _ := by funext p;exact mul_left_comm ..

def reader (H F : Z → ℝ) (s : ℝ) : Operator (Z × Z) :=
  (1/2:ℂ) • (1 + exchangeOp H F s)

theorem herm (H F : Z → ℝ) (s : ℝ) : SymmetricOp (exchangeOp H F s) := by
  intro x y
  rw [dot,dot]
  refine Fintype.sum_equiv (Equiv.prodComm Z Z) _ _ fun p => ?_
  change conj (x p) * (coeff H F s p * y p.swap) =
    conj (coeff H F s p.swap * x p.swap.swap) * y p.swap
  rw [map_mul,symm,Prod.swap_swap]
  ring

theorem contracts (H F : Z → ℝ) (s : ℝ) (u : Z × Z → ℂ) :
    weight (exchangeOp H F s u) ≤ weight u := by
  rw [weight,weight,← Equiv.sum_comp (Equiv.prodComm Z Z) (fun i => Complex.normSq (u i))]
  refine sum_le_sum fun p _ => ?_
  change Complex.normSq (coeff H F s p * u p.swap) ≤ Complex.normSq (u p.swap)
  rw [map_mul,Complex.normSq_eq_norm_sq]
  exact mul_le_of_le_one_left (Complex.normSq_nonneg _) (by
    simpa using pow_le_pow_left₀ (norm_nonneg _) (limit H F s p) 2)

theorem valid (H F : Z → ℝ) (s : ℝ) : Effect (reader H F s) := by
  have a (u : Z × Z → ℂ) : |(dot u (exchangeOp H F s u)).re| ≤ weight u := by
    apply le_of_sq_le_sq _ (weight_nn u)
    rw [sq_abs]
    exact (re_sq ..).trans (by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (contracts ..) (weight_nn _))
  have b (u : Z × Z → ℂ) :
      mean (reader H F s) u = (weight u + (dot u (exchangeOp H F s u)).re)/2 := by
    simp [reader,mean,dot_scale_r,dot_add_r,dot_self,Complex.mul_re]
    ring
  constructor
  · intro u v
    simp only [reader,LinearMap.smul_apply,LinearMap.add_apply,Module.End.one_apply,
      dot_scale_r,dot_scale_l,map_div₀,map_ofNat,map_one,dot_add_r]
    rw [← dual v (u+exchangeOp H F s u),dot_add_r,map_add,dual,dual,herm H F s]
  · intro u
    rw [b]
    linarith [(abs_le.mp (a u)).1]
  intro u
  rw [b]
  linarith [(abs_le.mp (a u)).2]

end ClockNetwork.ExchangeRead
