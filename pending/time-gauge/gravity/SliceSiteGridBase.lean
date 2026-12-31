import SliceConeSpan
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Finite operator averages on translated torus grids -/
noncomputable section
namespace ADM.Slice.SiteGrid
open Pair LocalAction.Torus
open scoped Real
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 900000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {n : ℕ} {M k d ε : ℝ}

/-- Each site has weight 1/n³. The bounds below use positive n. -/
def average (A : X → Op F) (n : ℕ) (z : X) : Op F :=
  (1 / (n:ℝ)^3) • ∑ p : Fin 3 → Fin n, A (z + grid n p)

theorem average_norm (A : X → Op F) (hA : ∀ x, ‖A x‖ ≤ M) (hn : 0 < n) (z : X) :
    ‖average A n z‖ ≤ M := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [average,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have hb : ‖∑ p : Fin 3 → Fin n, A (z + grid n p)‖ ≤ (n:ℝ)^3 * M := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.card_univ,grid_card,nsmul_eq_mul,Nat.cast_pow] using
      Finset.sum_le_card_nsmul Finset.univ (fun p => ‖A (z + grid n p)‖)
        M (fun _ _ => hA _)
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1 / (n:ℝ)^3)).trans_eq
    (by field_simp)

theorem average_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : X → Op E) (hA : ∀ x, IsSelfAdjoint (A x)) (n : ℕ) (z : X) :
    IsSelfAdjoint (average A n z) := by
  change star (average A n z) = average A n z
  simp only [average,star_smul,star_trivial,star_sum,(hA _).star_eq]

/-- At most one site can fall in the closed exceptional region, with no
    restriction on the torus translation z or on the other site y. -/
theorem exceptional (y : X) (hk : 0 < k) (hn : 0 < n) (hd : d < k/(2*π*(n:ℝ)))
    (z : X) :
    ∃ i : Fin 3 → Fin n, ∀ p, p ≠ i → d < k * chord (z + grid n p) y := by
  have near (p : Fin 3 → Fin n) (he : k * chord (z + grid n p) y ≤ d) :
      chord y (z + grid n p) < 1 / (π * (n:ℝ)) / 2 := by
    rw [chord_symm y]
    apply lt_of_mul_lt_mul_left _ hk.le
    exact he.trans_lt (hd.trans_eq (by ring))
  by_cases he : ∃ i : Fin 3 → Fin n, k * chord (z + grid n i) y ≤ d
  · obtain ⟨i,hi⟩ := he
    exact ⟨i,fun p hpi => lt_of_not_ge fun hp =>
      hpi (grid_unique_near z y (near p hp) (near i hi))⟩
  · exact ⟨fun _ => ⟨0,hn⟩, fun p _ => lt_of_not_ge fun hp => he ⟨p,hp⟩⟩

/-- Round up to a grid whose cell cost is cubic in the ratio d/k.
    The hypothesis d > 0 is essential for the reciprocal-cardinality bound. -/
theorem choose_grid (hk : 0 < k) (hd : 0 < d) (hs : d ≤ k/(4*π)) :
    ∃ n : ℕ, 0 < n ∧ d < k/(2*π*(n:ℝ)) ∧ 1/(n:ℝ)^3 ≤ (4*π*d/k)^3 := by
  let R := k / (4*π*d)
  have hr : 1 ≤ R := by
    rw [show R = k / (4*π*d) from rfl,one_le_div (by positivity)]
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hs
  have hp := zero_lt_one.trans_le hr
  let i := ⌈R⌉₊
  have hi : 0 < i := Nat.ceil_pos.mpr hp
  have hi' : 0 < (i:ℝ) := by exact_mod_cast hi
  have hi₁ : R ≤ (i:ℝ) := Nat.le_ceil R
  have hi₂ : (i:ℝ) < 2*R :=
    (Nat.ceil_lt_add_one hp.le).trans_le (by linarith only [hr])
  refine ⟨i,hi,?_,?_⟩
  · apply (lt_div_iff₀ (by positivity)).mpr
    have hb := (lt_div_iff₀ (show 0 < 4*π*d by positivity)).mp
      (show (i:ℝ)/2 < k/(4*π*d) from by change (i:ℝ)/2 < R; linarith only [hi₂])
    convert hb using 1
    ring
  · rw [one_div,← inv_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [← one_div,div_le_div_iff₀ hi' hk,one_mul]
    exact (div_le_iff₀ (by positivity)).mp hi₁ |>.trans_eq (mul_comm _ _)

#print axioms average_norm
#print axioms average_self
#print axioms exceptional
#print axioms choose_grid
end ADM.Slice.SiteGrid
