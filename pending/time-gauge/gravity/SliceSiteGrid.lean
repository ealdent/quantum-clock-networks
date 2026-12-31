import SliceSiteGridBase

/-! # Sparse commutators inside a shrinking spatial cone -/

noncomputable section
namespace ADM.Slice.SiteGrid
open Pair LocalAction.Torus
open scoped Real
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 900000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {n : ℕ} {M k d ε : ℝ}

theorem average_bracket (A : X → Op F) (B : Op F) (n : ℕ) (z : X) :
    average A n z * B - B * average A n z =
      average (fun x => A x * B - B * A x) n z := by
  rw [average,smul_mul_assoc,mul_smul_comm,← smul_sub,
    Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  rfl

/-- One site incurs the full cost. All other sites cost at most ε.
    No regularity, measurability or adjoint assumptions are needed. -/
theorem bound (A : X → Op F) (B : Op F) (y : X) (hA : ∀ x, ‖A x‖ ≤ M)
    (hk : 0 < k) (hn : 0 < n) (hd : d < k/(2*π*(n:ℝ))) (hε : 0 ≤ ε)
    (hout : ∀ x, d < k * chord x y → ‖A x * B - B * A x‖ ≤ ε) (z : X) :
    ‖average A n z * B - B * average A n z‖ ≤ ε + 2*M*‖B‖/(n:ℝ)^3 := by
  classical
  obtain ⟨i,hi⟩ := exceptional y hk hn hd z
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let T (p : Fin 3 → Fin n) := A (z + grid n p) * B - B * A (z + grid n p)
  have hs (p : Fin 3 → Fin n) : ‖T p‖ ≤ ε + if p = i then 2*M*‖B‖ else 0 := by
    by_cases hp : p = i
    · rw [if_pos hp]
      have ht := mul_le_mul_of_nonneg_right (hA (z + grid n p)) (norm_nonneg B)
      refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
      rw [mul_comm ‖B‖]
      linarith only [ht,hε]
    · rw [if_neg hp,add_zero]
      exact hout _ (hi _ hp)
  have hsum : ‖∑ p, T p‖ ≤ (n:ℝ)^3*ε + 2*M*‖B‖ := by
    refine (norm_sum_le _ T).trans ((Finset.sum_le_sum (fun p _ => hs p)).trans_eq ?_)
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,grid_card,
      nsmul_eq_mul,Nat.cast_pow,Fintype.sum_ite_eq' i (fun _ => 2*M*‖B‖)]
  rw [average_bracket,average,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1/(n:ℝ)^3)).trans_eq ?_
  field_simp

theorem exact_bound (A : X → Op F) (B : Op F) (y : X) (hA : ∀ x, ‖A x‖ ≤ M)
    (hk : 0 < k) (hn : 0 < n) (hd : d < k/(2*π*(n:ℝ)))
    (hout : ∀ x, d < k * chord x y → Commute (A x) B) (z : X) :
    ‖average A n z * B - B * average A n z‖ ≤ 2*M*‖B‖/(n:ℝ)^3 := by
  rw [← zero_add (2*M*‖B‖/(n:ℝ)^3)]
  exact bound A B y hA hk hn hd le_rfl (fun x hx => by
    rw [(hout x hx).eq,sub_self,norm_zero]) z

/-- The same positive grid size works for every center, operator and translation. -/
theorem cubic (hk : 0 < k) (hd : 0 < d) (hs : d ≤ k/(4*π)) :
    ∃ n : ℕ, 0 < n ∧ ∀ (A : X → Op F) (B : Op F) (y : X) {M ε : ℝ},
      (∀ x, ‖A x‖ ≤ M) → 0 ≤ ε →
      (∀ x, d < k * chord x y → ‖A x * B - B * A x‖ ≤ ε) → ∀ z : X,
      ‖average A n z * B - B * average A n z‖ ≤ ε + 2*M*‖B‖*(4*π*d/k)^3 := by
  obtain ⟨n,hn,ht,hr⟩ := choose_grid hk hd hs
  refine ⟨n,hn,?_⟩
  intro A B y M ε hA hε hout z
  have hm := (norm_nonneg _).trans (hA y)
  refine (bound A B y hA hk hn ht hε hout z).trans (add_le_add le_rfl ?_)
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left hr (by positivity)

#print axioms average_bracket
#print axioms bound
#print axioms exact_bound
#print axioms cubic
end ADM.Slice.SiteGrid
