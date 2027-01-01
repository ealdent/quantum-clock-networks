import Overlap
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic

/- A change of description that is defined only for the solutions of a constraint. It keeps what the clock alone shows, and this includes products of two readings. -/
namespace Solutions
open Overlap
open scoped InnerProductSpace

variable {R J S : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [NormedAddCommGroup S] [InnerProductSpace ℂ S] {D : Dial ℂ R J S} {P : Submodule ℂ J} {W : J →ₗ[ℂ] J}

/-- `get` is what `put` is from the other side. -/
def Fits (D : Dial ℂ R J S) : Prop := ∀ r u Ψ, ⟪D.put r u, Ψ⟫_ℂ = ⟪u, D.get r Ψ⟫_ℂ

/-- All that is asked of the change of description: for solutions it keeps the mean values of the products of two readings of the clock. -/
def Same (D : Dial ℂ R J S) (P : Submodule ℂ J) (W : J →ₗ[ℂ] J) : Prop := ∀ r r', ∀ Φ ∈ P, ∀ Ψ ∈ P, ⟪D.reads r (W Φ), D.reads r' (W Ψ)⟫_ℂ = ⟪D.reads r Φ, D.reads r' Ψ⟫_ℂ

theorem seen (f : Fits D) (r r' : R) (Φ Ψ : J) : ⟪D.reads r Φ, D.reads r' Ψ⟫_ℂ = D.ov r r' * ⟪D.get r Φ, D.get r' Ψ⟫_ℂ := by
  simp only [Dial.reads, LinearMap.comp_apply]
  rw [f, D.meet, inner_smul_right]

/-- What the rest does between two readings that overlap can be seen on the clock. -/
theorem kept (f : Fits D) (s : Same D P W) {r r' : R} (o : D.ov r r' ≠ 0) {Φ Ψ : J} (hΦ : Φ ∈ P) (hΨ : Ψ ∈ P) : ⟪D.get r (W Φ), D.get r' (W Ψ)⟫_ℂ = ⟪D.get r Φ, D.get r' Ψ⟫_ℂ := by
  have := s r r' Φ hΦ Ψ hΨ
  rw [seen f, seen f] at this
  exact mul_left_cancel₀ o this

/-- **The clock alone shows whether the rest changes.** If the rest is in the same state at two linked readings, for two solutions or for one, then so it is in the other description. -/
theorem same_stays (f : Fits D) (s : Same D P W) (full : ∀ r u, ∃ Φ ∈ P, D.get r Φ = u) {r r' : R} (l : D.Linked r r') {Φ Ψ : J} (hΦ : Φ ∈ P) (hΨ : Ψ ∈ P) (e : D.get r Φ = D.get r' Ψ) :
    D.get r (W Φ) = D.get r' (W Ψ) := by
  have step : ∀ {r r'}, D.ov r r' ≠ 0 → ∀ {Φ Ψ}, Φ ∈ P → Ψ ∈ P → D.get r Φ = D.get r' Ψ → D.get r (W Φ) = D.get r' (W Ψ) := fun {r r'} o {Φ Ψ} hΦ hΨ e => by
    have k1 := kept f s o hΦ hΨ
    have k2 := kept f s (D.real r) hΦ hΦ
    have k3 := kept f s (D.real r') hΨ hΨ
    rw [e] at k1 k2
    have n1 : ‖D.get r (W Φ)‖ = ‖D.get r' Ψ‖ := by rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ _ _ _ _ (D.get r' Ψ), k2]
    have n2 : ‖D.get r' (W Ψ)‖ = ‖D.get r' Ψ‖ := by rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ _ _ _ _ (D.get r' Ψ), k3]
    have : ‖D.get r (W Φ) - D.get r' (W Ψ)‖ ^ 2 = 0 := by
      rw [@norm_sub_sq ℂ, k1, n1, n2, inner_self_eq_norm_sq_to_K]
      norm_cast; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this))
  revert Ψ
  induction l with
  | refl => intro Ψ hΨ e; exact step (D.real r) hΦ hΨ e
  | @tail b c _ o ih =>
    intro Ψ hΨ e
    obtain ⟨X, hX, x⟩ := full b (D.get r Φ)
    exact (ih hX x.symm).trans (step o hX hΨ (x.trans e))

/-- **Also for solutions alone the clock fixes the history.** One map `U`, the same at every reading, leads from one description to the other. It keeps all products of states. -/
theorem one_map (f : Fits D) (s : Same D P W) (full : ∀ r u, ∃ Φ ∈ P, D.get r Φ = u) (all : ∀ r r', D.Linked r r') [Nonempty R] :
    ∃ U : S → S, (∀ r, ∀ Ψ ∈ P, D.get r (W Ψ) = U (D.get r Ψ)) ∧ ∀ u v, ⟪U u, U v⟫_ℂ = ⟪u, v⟫_ℂ := by
  obtain ⟨r₀⟩ := ‹Nonempty R›
  choose X hX x using full r₀
  refine ⟨fun u => D.get r₀ (W (X u)), fun r Ψ hΨ => ?_, fun u v => ?_⟩
  · exact same_stays f s full (all r r₀) hΨ (hX _) (x _).symm
  · rw [kept f s (D.real r₀) (hX u) (hX v), x, x]

#print axioms kept
#print axioms same_stays
#print axioms one_map
end Solutions
