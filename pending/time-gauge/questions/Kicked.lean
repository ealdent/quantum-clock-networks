import Beats

/- A universe with one free field, and anything else beside it. If a push on the field makes it run away, almost every question tells time and law. -/
namespace Kicked
open Typical Untold Bare Beats Filter
open scoped Topology InnerProductSpace

variable {J D : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  {V : ℝ → J →ₗᵢ[ℂ] J} {ι : D →ₗᵢ[ℂ] J} {U : ℝ → D → D} {H : D →ₗ[ℂ] J} {ψ : D →ₗ[ℂ] ℂ}

/-- If no state stays away for ever, any two states come back together. -/
theorem both (w : World V ι U H ψ) (no : ¬∃ x : D, Away V ι x) (x y : D) : ∃ s : ℕ → ℝ, Tendsto (fun n => |s n|) atTop atTop ∧ Tendsto (fun n => V (s n) (ι x)) atTop (𝓝 (ι x)) ∧ Tendsto (fun n => V (s n) (ι y)) atTop (𝓝 (ι y)) := by
  obtain ⟨s, inf, h⟩ := AllOrNone.returns w (c := ![x, y]) fun far => no (single w far)
  exact ⟨s, inf, AllOrNone.mem.mp (h 0), AllOrNone.mem.mp (h 1)⟩

/-- **A push that makes a difference.** Let `S` be a push. Let the pushed state move as the state that is not pushed, but with an extra motion `T t`, up to a number `c t`. Let the extra motion carry the state `x` away. Then some state never comes back. -/
theorem away (w : World V ι U H ψ) {S : J →ₗᵢ[ℂ] J} {T : ℝ → J →ₗᵢ[ℂ] J} {c : ℝ → ℂ} {x y : D} (x0 : x ≠ 0) (c1 : ∀ t, ‖c t‖ = 1) (push : S (ι x) = ι y)
    (extra : ∀ t, V t (S (ι x)) = c t • S (T t (V t (ι x)))) (gone : ∀ s : ℕ → ℝ, Tendsto (fun n => |s n|) atTop atTop → Tendsto (fun n => ⟪ι x, T (s n) (ι x)⟫_ℂ) atTop (𝓝 0)) : ∃ x : D, Away V ι x := by
  by_contra no
  obtain ⟨s, inf, hx, hy⟩ := both w no x y
  have l : Tendsto (fun n => ‖V (s n) (ι y) - ι y‖ + ‖V (s n) (ι x) - ι x‖) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hy).add (tendsto_iff_norm_sub_tendsto_zero.mp hx)
  have m : Tendsto (fun n => c (s n) • T (s n) (ι x)) atTop (𝓝 (ι x)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) l)
    have e₁ : ‖c (s n) • T (s n) (V (s n) (ι x)) - ι x‖ = ‖V (s n) (ι y) - ι y‖ := by
      rw [← push, extra, ← S.map_smul, ← map_sub S, S.norm_map]
    have e₂ : ‖c (s n) • T (s n) (V (s n) (ι x)) - c (s n) • T (s n) (ι x)‖ = ‖V (s n) (ι x) - ι x‖ := by
      rw [← smul_sub, norm_smul, c1, one_mul, ← map_sub (T (s n)), (T (s n)).norm_map]
    rw [← e₁, ← e₂]
    calc ‖c (s n) • T (s n) (ι x) - ι x‖ = ‖(c (s n) • T (s n) (V (s n) (ι x)) - ι x) - (c (s n) • T (s n) (V (s n) (ι x)) - c (s n) • T (s n) (ι x))‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  have i : Tendsto (fun n => ‖⟪ι x, c (s n) • T (s n) (ι x)⟫_ℂ‖) atTop (𝓝 ‖⟪ι x, ι x⟫_ℂ‖) := (tendsto_const_nhds.inner m).norm
  have z : Tendsto (fun n => ‖⟪ι x, c (s n) • T (s n) (ι x)⟫_ℂ‖) atTop (𝓝 0) := by
    have := (gone s inf).norm
    rw [norm_zero] at this
    exact this.congr fun n => by rw [inner_smul_right, norm_mul, c1, one_mul]
  have q := tendsto_nhds_unique i z
  rw [norm_eq_zero, inner_self_eq_zero] at q
  exact x0 (ι.injective (by rw [q, map_zero]))

/-- **One free field is enough.** Under the same assumptions, near every question with two or more "yes" states there is a question that tells time and law, for ever. Nothing is assumed about the rest of the universe. -/
theorem time (w : World V ι U H ψ) (dense : DenseRange ι) (state : Decided.State ψ) {S : J →ₗᵢ[ℂ] J} {T : ℝ → J →ₗᵢ[ℂ] J} {c : ℝ → ℂ} {x y : D} (x0 : x ≠ 0) (c1 : ∀ t, ‖c t‖ = 1) (push : S (ι x) = ι y)
    (extra : ∀ t, V t (S (ι x)) = c t • S (T t (V t (ι x)))) (gone : ∀ s : ℕ → ℝ, Tendsto (fun n => |s n|) atTop atTop → Tendsto (fun n => ⟪ι x, T (s n) (ι x)⟫_ℂ) atTop (𝓝 0)) (k : ℕ) :
    Dense {c : Fin (k + 2) → D | Tells V ι ψ c} := (exactly w dense state).mp (away w x0 c1 push extra gone) k

#print axioms both
#print axioms away
#print axioms time
end Kicked
