import Price

/- The clock and the rest may act on each other. Then a change of the universe takes readings to readings only nearly. How far can the law of the rest differ from reading to reading? -/
namespace Disturbed
open Overlap Price

variable {R J S : Type*} [NormedAddCommGroup J] [NormedSpace ℂ J] [NormedAddCommGroup S] [NormedSpace ℂ S] {D : Dial ℂ R J S} {V : J →ₗ[ℂ] J} {φ : R → R} {ε : ℝ}

/-- The change `V` takes the reading `r` to the reading `φ r` up to the error `ε`. -/
def Nearly (D : Dial ℂ R J S) (V : J →ₗ[ℂ] J) (φ : R → R) (ε : ℝ) : Prop := ∀ r Ψ, ‖V (D.reads r Ψ) - D.reads (φ r) (V Ψ)‖ ≤ ε * ‖Ψ‖

/-- The law that is seen at the reading `r`: put the clock at `r`, change the universe, and look at the rest when the clock is at `φ r`. -/
def law (D : Dial ℂ R J S) (V : J →ₗ[ℂ] J) (φ : R → R) (r : R) : S →ₗ[ℂ] S := D.get (φ r) ∘ₗ V ∘ₗ D.put r

theorem compare (n : Unit D) (h : Nearly D V φ ε) (r r' : R) (u : S) : ‖D.ov (φ r) (φ r') • law D V φ r' u - D.ov r r' • law D V φ r u‖ ≤ 2 * ε * ‖u‖ := by
  have a := (n.get (φ r) _).trans (h r' (D.put r' u))
  have b := (n.get (φ r) _).trans (h r (D.put r' u))
  simp only [Dial.reads, LinearMap.comp_apply, D.meet, map_sub, map_smul, n.one, one_smul, n.put] at a b
  simp only [law, LinearMap.comp_apply]
  calc _ = ‖(D.ov r r' • D.get (φ r) (V (D.put r u)) - D.get (φ r) (V (D.put r' u))) + (D.get (φ r) (V (D.put r' u)) - D.ov (φ r) (φ r') • D.get (φ r') (V (D.put r' u)))‖ := by rw [← norm_neg]; congr 1; abel
    _ ≤ ε * ‖u‖ + ε * ‖u‖ := (norm_add_le _ _).trans (add_le_add b a)
    _ = _ := by ring

/-- **A law that changes with time disturbs the clock.** If the law is not the same at two readings, the change of the universe does not take readings to readings: the error is at least half of the overlap
    times the difference of the laws. In other words, how far the law can change from reading to reading can be seen from the clock. -/
theorem changes (n : Unit D) (h : Nearly D V φ ε) (cov : ∀ r r', D.ov (φ r) (φ r') = D.ov r r') (r r' : R) (u : S) : ‖D.ov r r'‖ * ‖law D V φ r' u - law D V φ r u‖ ≤ 2 * ε * ‖u‖ := by
  have := compare n h r r' u
  rwa [cov, ← smul_sub, norm_smul] at this

/-- Along a chain of `N` steps the differences add up. -/
theorem along (n : Unit D) (h : Nearly D V φ ε) (cov : ∀ r r', D.ov (φ r) (φ r') = D.ov r r') (c : ℕ → R) {o : ℝ} (o0 : 0 < o) (N : ℕ) (big : ∀ k < N, o ≤ ‖D.ov (c k) (c (k + 1))‖) (u : S) :
    ‖law D V φ (c N) u - law D V φ (c 0) u‖ ≤ N * (2 * ε / o * ‖u‖) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have a := ih fun k hk => big k (by omega)
    have b := changes n h cov (c N) (c (N + 1)) u
    have b' : ‖law D V φ (c (N + 1)) u - law D V φ (c N) u‖ ≤ 2 * ε / o * ‖u‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ o0, mul_comm]
      exact (mul_le_mul_of_nonneg_right (big N (by omega)) (norm_nonneg _)).trans b
    calc _ = ‖(law D V φ (c (N + 1)) u - law D V φ (c N) u) + (law D V φ (c N) u - law D V φ (c 0) u)‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add b' a)
      _ = _ := by push_cast; ring

/-- **The history nearly obeys the law.** In a state that the change leaves as it is, the state of the rest at the reading `φ r` is the law at `r` applied to the state at `r`, up to the error `ε`. -/
theorem history (n : Unit D) (h : Nearly D V φ ε) {Ψ : J} (rest : V Ψ = Ψ) (r : R) : ‖law D V φ r (D.get r Ψ) - D.get (φ r) Ψ‖ ≤ ε * ‖Ψ‖ := by
  have a := (n.get (φ r) _).trans (h r Ψ)
  simp only [Dial.reads, LinearMap.comp_apply, map_sub, D.meet, n.one, one_smul, rest] at a
  exact a

#print axioms compare
#print axioms changes
#print axioms along
#print axioms history
end Disturbed
