import ClockFlow.Adjacent

/-! N exact zero returns force N+1 linearly independent directions
even after applying the possibly singular commutator form. -/
noncomputable section
namespace ClockFlow.Arrow
open Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] E} {a b x y : E} {i j k : ℤ}

open Finset
variable {N : ℕ}

theorem triangular (h : inner ℝ b a ≠ 0)
    (s : ∀ i : ℤ, 0 < i → i ≤ N → inner ℝ b (tick U i a) = 0) :
    LinearIndependent ℝ (fun j : Fin (N+1) => tick U j.val a) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g d j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have e := congrArg (fun v => inner ℝ (tick U j.val b) v) d
    dsimp only at e
    rw [inner_sum,inner_zero_right,sum_eq_single_of_mem j (mem_univ _),real_inner_smul_right,
      translate] at e
    · exact (mul_eq_zero.mp e).resolve_right h
    intro l _ n
    rw [real_inner_smul_right,relative]
    rcases lt_or_gt_of_ne n with u|u
    · rw [ih _ u,zero_mul]
    rw [s _ (by omega) (by omega),mul_zero]

namespace Polar
variable (P : Polar E)

def listen (b : E) := P.U (-P.R b)

theorem listen_norm (b : E) : ‖P.listen b‖ ≤ ‖b‖ := by
  rw [listen,P.U.norm_map,norm_neg]
  nlinarith [P.contract b,sq_nonneg ‖P.C b‖,norm_nonneg b]

theorem raw (a b : E) (k : ℤ) :
    inner ℝ (P.listen b) (tick P.U k a) = P.probe a b (k-1) := by
  rw [listen,← P.clock_step,relative,inner_neg_left,P.skew,neg_neg]
  rfl

theorem powers (a : E) (k : ℕ) :
    tick P.U k (P.R a) = P.R (tick P.U k a) := by
  induction k with
  | zero => rw [Nat.cast_zero,origin,origin]
  | succ k ih => rw [Nat.cast_succ,P.translated,P.translated,ih,P.synced]

theorem applied (a b : E) (k : ℕ) :
    inner ℝ (P.U b) (tick P.U k (P.R a)) = P.probe a b ((k:ℤ)-1) := by
  rw [P.powers,← neg_neg (inner ℝ _ _),← P.skew,← inner_neg_left,
    P.synced,← map_neg]
  exact P.raw a b k

theorem count (h : P.probe a b (-1) ≠ 0)
    (s : ∀ j : ℕ, j < N → P.probe a b j = 0) :
    N+1 = Module.finrank ℝ ↥(span ℝ (Set.range
      (fun j : Fin (N+1) => tick P.U j.val (P.R a)))) := by
  have d := P.applied a b 0
  rw [Nat.cast_zero,origin,zero_sub] at d
  have p : inner ℝ (P.U b) (P.R a) ≠ 0 := d ▸ h
  have v : ∀ j : ℤ, 0 < j → j ≤ N → inner ℝ (P.U b) (tick P.U j (P.R a)) = 0 := by
    intro j u w
    obtain ⟨k,t⟩ : ∃ k : ℕ, j = ↑(k+1:ℕ) := ⟨(j-1).toNat,by omega⟩
    rw [t,P.applied,Nat.cast_succ,add_sub_cancel_right,s _ (by omega)]
  rw [finrank_span_eq_card (triangular p v),Fintype.card_fin]

theorem dimension [FiniteDimensional ℝ E] (h : P.probe a b (-1) ≠ 0)
    (s : ∀ j : ℕ, j < N → P.probe a b j = 0) :
    N+1 ≤ Module.finrank ℝ (LinearMap.range P.R) := by
  rw [P.count h s]
  apply Submodule.finrank_mono
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨_,(P.powers _ _).symm⟩

end Polar
end ClockFlow.Arrow
