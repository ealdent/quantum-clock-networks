import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic

/- **Everything comes back.** The universe as a whole does not change and its state has a finite length. It has two parts that do not act on each other, a clock and the rest. Nothing is assumed about how many states the parts have or about their energies. Then the clock and the rest move against each other in such a way that they come back, as close as one likes, again and again. So nothing that the clock and the rest show together can grow for ever. -/
namespace Comeback
open scoped InnerProductSpace
open Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Finitely many of the states that the movement reaches are close to all of them. -/
def Narrow (go : ℝ → V →ₗᵢ[ℂ] V) (Ψ : V) : Prop := ∀ ε > 0, ∃ F : Finset V, ∀ t, ∃ x ∈ F, ‖go t Ψ - x‖ < ε

/-- Then the state comes back, as close as one likes and as late as one likes. -/
theorem again {go : ℝ → V →ₗᵢ[ℂ] V} (group : ∀ s t v, go (s + t) v = go s (go t v)) {Ψ : V} (h : Narrow go Ψ) {ε : ℝ} (hε : 0 < ε) (T : ℝ) : ∃ t, T ≤ t ∧ ‖go t Ψ - Ψ‖ < ε := by
  obtain ⟨F, hF⟩ := h (ε / 2) (half_pos hε)
  set S : ℝ := max T 1 with hS
  have S1 : 1 ≤ S := le_max_right _ _
  choose c hc hd using fun n : ℕ => hF (n * S)
  obtain ⟨m, n, hmn, e⟩ : ∃ m n : ℕ, m < n ∧ c m = c n := by
    have : ¬Function.Injective fun n : ℕ => (⟨c n, hc n⟩ : F) := not_injective_infinite_finite _
    simp only [Function.Injective, not_forall] at this
    obtain ⟨m, n, e, ne⟩ := this
    have e' : c m = c n := congrArg Subtype.val e
    rcases lt_or_gt_of_ne ne with l | l
    · exact ⟨m, n, l, e'⟩
    · exact ⟨n, m, l, e'.symm⟩
  refine ⟨((n - m : ℕ) : ℝ) * S, ?_, ?_⟩
  · have : (1 : ℝ) ≤ ((n - m : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hmn
    calc T ≤ S := le_max_left _ _
      _ = 1 * S := (one_mul S).symm
      _ ≤ _ := by gcongr
  · have k : go (n * S) Ψ = go (m * S) (go (((n - m : ℕ) : ℝ) * S) Ψ) := by
      rw [← group]
      congr 2
      rw [Nat.cast_sub hmn.le]
      ring
    have d : ‖go (n * S) Ψ - go (m * S) Ψ‖ < ε := by
      calc _ = ‖(go (n * S) Ψ - c n) - (go (m * S) Ψ - c m)‖ := by rw [e]; congr 1; abel
        _ ≤ ‖go (n * S) Ψ - c n‖ + ‖go (m * S) Ψ - c m‖ := norm_sub_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add (hd n) (hd m)
        _ = ε := add_halves ε
    rwa [k, ← map_sub, LinearIsometry.norm_map] at d

/-- Two parts of the universe. `A t` moves the clock and `B t` moves the rest. `P n` keeps finitely many states of the clock, `Q n` finitely many states of the rest, and more and more of them. Both together keep only finitely many states. A movement of one part leaves alone what is kept of the other. -/
structure Parted (A B : ℝ → V →ₗᵢ[ℂ] V) (P Q : ℕ → V →L[ℂ] V) : Prop where
  small : ∀ n v, ‖P n v‖ ≤ ‖v‖
  clock : ∀ n t v, P n (B t v) = B t (P n v)
  other : ∀ n t v, Q n (A t v) = A t (Q n v)
  fillP : ∀ v, Tendsto (fun n => P n v) atTop (𝓝 v)
  fillQ : ∀ v, Tendsto (fun n => Q n v) atTop (𝓝 v)
  few : ∀ n, ∃ W : Submodule ℂ V, FiniteDimensional ℂ W ∧ ∀ v, P n (Q n v) ∈ W

/-- **If the whole does not change, each part comes back relative to the other.** The state `Ψ` is any state of finite length that does not change when both parts move. -/
theorem narrow {A B : ℝ → V →ₗᵢ[ℂ] V} {P Q : ℕ → V →L[ℂ] V} (parted : Parted A B P Q) {Ψ : V} (back : ∀ t, ∃ (p : ℂ) (s : ℝ), ‖p‖ = 1 ∧ A t Ψ = p • B s Ψ) : Narrow A Ψ := fun ε hε => by
  have e3 : 0 < ε / 4 := by positivity
  obtain ⟨n, hP, hQ⟩ : ∃ n, ‖P n Ψ - Ψ‖ < ε / 4 ∧ ‖Q n Ψ - Ψ‖ < ε / 4 := by
    have h1 := (Metric.tendsto_nhds.mp (parted.fillP Ψ)) _ e3
    have h2 := (Metric.tendsto_nhds.mp (parted.fillQ Ψ)) _ e3
    obtain ⟨n, a, b⟩ := (h1.and h2).exists
    exact ⟨n, by rwa [dist_eq_norm] at a, by rwa [dist_eq_norm] at b⟩
  obtain ⟨W, fin, hW⟩ := parted.few n
  have near : ∀ t, ‖A t Ψ - P n (Q n (A t Ψ))‖ < ε / 2 := fun t => by
    obtain ⟨p, s, p1, h⟩ := back t
    have a : ‖Q n (A t Ψ) - A t Ψ‖ < ε / 4 := by rwa [parted.other, ← map_sub, LinearIsometry.norm_map]
    have b : ‖P n (A t Ψ) - A t Ψ‖ < ε / 4 := by rwa [h, map_smul, parted.clock, ← smul_sub, norm_smul, p1, one_mul, ← map_sub, LinearIsometry.norm_map]
    have c : ‖P n (Q n (A t Ψ) - A t Ψ)‖ < ε / 4 := (parted.small n _).trans_lt a
    calc _ = ‖P n (Q n (A t Ψ) - A t Ψ) + (P n (A t Ψ) - A t Ψ)‖ := by rw [← norm_neg, map_sub]; congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ < ε / 4 + ε / 4 := add_lt_add c b
      _ = ε / 2 := by ring
  have prop : ProperSpace W := FiniteDimensional.proper ℂ W
  have comp : IsCompact (Metric.closedBall (0 : W) (‖Ψ‖ + ε / 2)) := isCompact_closedBall _ _
  obtain ⟨F, -, hF⟩ := comp.finite_cover_balls (e := ε / 2) (by positivity)
  classical
  refine ⟨hF.1.toFinset.image (fun w : W => (w : V)), fun t => ?_⟩
  have m : (⟨P n (Q n (A t Ψ)), hW _⟩ : W) ∈ Metric.closedBall (0 : W) (‖Ψ‖ + ε / 2) := by
    rw [mem_closedBall_zero_iff]
    change ‖P n (Q n (A t Ψ))‖ ≤ _
    have := norm_sub_norm_le (P n (Q n (A t Ψ))) (A t Ψ)
    rw [norm_sub_rev, LinearIsometry.norm_map] at this
    linarith [near t]
  obtain ⟨w, wF, hw⟩ := Set.mem_iUnion₂.mp (hF.2 m)
  refine ⟨w, Finset.mem_image.mpr ⟨w, hF.1.mem_toFinset.mpr wF, rfl⟩, ?_⟩
  have hw' : ‖P n (Q n (A t Ψ)) - (w : V)‖ < ε / 2 := by simpa [dist_eq_norm] using hw
  calc _ = ‖(A t Ψ - P n (Q n (A t Ψ))) + (P n (Q n (A t Ψ)) - (w : V))‖ := by congr 1; abel
    _ ≤ _ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (near t) hw'
    _ = ε := add_halves ε

/-- What `X` shows at the time `t`. `X` can be any question about the clock and the rest together, for instance whether the clock has a certain reading and the rest a certain property. -/
noncomputable def seen (go : ℝ → V →ₗᵢ[ℂ] V) (X : V →L[ℂ] V) (Ψ : V) (t : ℝ) : ℝ := (⟪go t Ψ, X (go t Ψ)⟫_ℂ).re

theorem close {go : ℝ → V →ₗᵢ[ℂ] V} (group : ∀ s t v, go (s + t) v = go s (go t v)) (X : V →L[ℂ] V) (Ψ : V) (s t : ℝ) : |seen go X Ψ (s + t) - seen go X Ψ s| ≤ 2 * ‖X‖ * ‖Ψ‖ * ‖go t Ψ - Ψ‖ := by
  set x := go s Ψ with hx
  set y := go (s + t) Ψ with hy
  have d : ‖y - x‖ = ‖go t Ψ - Ψ‖ := by rw [hy, hx, group, ← map_sub, LinearIsometry.norm_map]
  have nx : ‖x‖ = ‖Ψ‖ := LinearIsometry.norm_map _ _
  have ny : ‖y‖ = ‖Ψ‖ := LinearIsometry.norm_map _ _
  have e : ⟪y, X y⟫_ℂ - ⟪x, X x⟫_ℂ = ⟪y, X (y - x)⟫_ℂ + ⟪y - x, X x⟫_ℂ := by rw [map_sub, inner_sub_right, inner_sub_left]; ring
  have a : ‖⟪y, X (y - x)⟫_ℂ‖ ≤ ‖Ψ‖ * (‖X‖ * ‖y - x‖) := (norm_inner_le_norm _ _).trans (by rw [ny]; gcongr; exact X.le_opNorm _)
  have b : ‖⟪y - x, X x⟫_ℂ‖ ≤ ‖y - x‖ * (‖X‖ * ‖Ψ‖) := (norm_inner_le_norm _ _).trans (by gcongr; exact (X.le_opNorm _).trans_eq (by rw [nx]))
  calc _ = |(⟪y, X y⟫_ℂ - ⟪x, X x⟫_ℂ).re| := by rw [Complex.sub_re]; rfl
    _ ≤ ‖⟪y, X y⟫_ℂ - ⟪x, X x⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖Ψ‖ * (‖X‖ * ‖y - x‖) + ‖y - x‖ * (‖X‖ * ‖Ψ‖) := by rw [e]; exact (norm_add_le _ _).trans (add_le_add a b)
    _ = _ := by rw [d]; ring

/-- **Nothing grows for ever.** If what `X` shows never decreases, then it never changes. -/
theorem never {go : ℝ → V →ₗᵢ[ℂ] V} (group : ∀ s t v, go (s + t) v = go s (go t v)) {Ψ : V} (h : Narrow go Ψ) (X : V →L[ℂ] V) (mono : Monotone (seen go X Ψ)) (s t : ℝ) : seen go X Ψ s = seen go X Ψ t := by
  wlog st : s ≤ t generalizing s t
  · exact (this t s (le_of_not_ge st)).symm
  refine le_antisymm (mono st) (le_of_forall_pos_lt_add fun ε hε => ?_)
  set C : ℝ := 2 * ‖X‖ * ‖Ψ‖ + 1 with hC
  have C0 : 0 < C := by positivity
  obtain ⟨r, hr, small⟩ := again group h (div_pos hε C0) (t - s)
  have c := close group X Ψ s r
  have m : seen go X Ψ t ≤ seen go X Ψ (s + r) := mono (by linarith)
  have b : 2 * ‖X‖ * ‖Ψ‖ * ‖go r Ψ - Ψ‖ < ε := by
    calc _ ≤ C * ‖go r Ψ - Ψ‖ := by gcongr; linarith
      _ < C * (ε / C) := by gcongr
      _ = ε := mul_div_cancel₀ _ C0.ne'
  have := (abs_le.mp c).2
  linarith

/-- **No lasting direction of time.** In an unchanging universe whose state has a finite length, nothing that a clock and the rest show together grows for ever, if they do not act on each other. -/
theorem no_lasting {A B : ℝ → V →ₗᵢ[ℂ] V} {P Q : ℕ → V →L[ℂ] V} (parted : Parted A B P Q) (group : ∀ s t v, A (s + t) v = A s (A t v)) {Ψ : V} (back : ∀ t, ∃ (p : ℂ) (s : ℝ), ‖p‖ = 1 ∧ A t Ψ = p • B s Ψ) (X : V →L[ℂ] V)
    (mono : Monotone (seen A X Ψ)) (s t : ℝ) : seen A X Ψ s = seen A X Ψ t := never group (narrow parted back) X mono s t

#print axioms again
#print axioms narrow
#print axioms close
#print axioms never
#print axioms no_lasting
end Comeback
