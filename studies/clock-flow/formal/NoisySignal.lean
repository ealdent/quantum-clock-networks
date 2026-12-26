import ClockFlow.TracePrice
import ClockFlow.ReturnError

/-! A lower bound from imperfect returns at one fixed pair.
The ambient dimension may be infinite. Only the responding subspace
is charged. The zero-error case has the stronger exact rank theorem. -/
noncomputable section
namespace ClockFlow.Arrow
open Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] E} {a b x y : E} {i j k : ℤ}

open NoisyRank FiniteSignal Real Finset Module
variable {N : ℕ} {ε q : ℝ}

namespace Polar
variable (P : Polar E)

def trail (N : ℕ) (x : E) (j : ℕ) := tick P.U (↑(N-j:ℕ)) x

theorem overlap {i j : ℕ} (s : i ≤ j) (p : j ≤ N) :
    inner ℝ (P.trail N (P.R a) i) (P.trail N (P.U b) j) =
      P.probe a b ((j:ℤ)-i-1) := by
  rw [trail,trail,real_inner_comm,relative,
    show (↑(N-i:ℕ):ℤ)-↑(N-j:ℕ)=↑(j-i:ℕ) by omega,P.applied]
  congr 1
  omega

theorem rows (u : ‖a‖ ≤ 1) (v : ‖b‖ ≤ 1)
    (h : q*(q+2*ε) ≤ (P.probe a b (-1))^2) (s : reverseError P a b N ≤ ε^2) :
    Readable (LinearMap.range P.R) (P.trail N (P.R a)) (P.trail N (P.U b)) (N+1) q ε := by
  constructor
  · intro j _
    exact ⟨_,(P.powers _ _).symm⟩
  · intro j _
    rw [trail,fixed_norm]
    nlinarith [P.contract a,sq_nonneg ‖P.C a‖,norm_nonneg a]
  · intro j _
    rw [trail,fixed_norm,P.U.norm_map]
    exact v
  · intro j d
    rw [P.overlap le_rfl (Nat.le_of_lt_succ d),sub_self,zero_sub]
    exact h
  intro j d
  have w := Nat.le_of_lt_succ d
  refine le_trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f :=
    fun k : ℕ => (P.probe a b k)^2) (range_mono w) (fun _ _ _ => sq_nonneg _))) s
  rw [← sum_range_reflect (fun k : ℕ => (P.probe a b k)^2)]
  apply sum_le_sum
  intro k e
  have x := mem_range.mp e
  rw [P.overlap x.le w,show (j:ℤ)-k-1=↑(j-1-k:ℕ) by omega]

theorem noisy_dimension [FiniteDimensional ℝ (LinearMap.range P.R)]
    (u : ‖a‖ ≤ 1) (v : ‖b‖ ≤ 1)
    (p : 0 < ε) (s : reverseError P a b N ≤ ε^2) :
    (N+1:ℝ) * (√((P.probe a b (-1))^2+ε^2)-ε)^2 ≤
      (finrank ℝ (LinearMap.range P.R):ℝ) := by
  have e := sq_sqrt (show 0 ≤ (P.probe a b (-1))^2+ε^2 by positivity)
  have q := sqrt_nonneg ((P.probe a b (-1))^2+ε^2)
  rw [← Nat.cast_succ]
  exact (P.rows u v (by nlinarith) s).bound
    (by nlinarith [sq_nonneg (P.probe a b (-1))]) p

end Polar
end ClockFlow.Arrow
