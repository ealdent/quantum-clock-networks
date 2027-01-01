import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith

/-! A static filter U and two real Hilbert vectors. The strict tail is
defined by all the probes that miss its generators. No spectral theorem. -/
noncomputable section
namespace ClockFlow.Arrow
open Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] E} {a b x y : E} {i j k : ℤ}

def tick (U : E ≃ₗᵢ[ℝ] E) (j : ℤ) (x : E) := (U^j) x

theorem join (U : E ≃ₗᵢ[ℝ] E) (i j : ℤ) (x : E) :
    tick U (i+j) x = tick U i (tick U j x) := by
  unfold tick
  rw [zpow_add]
  rfl

@[simp] theorem origin (U : E ≃ₗᵢ[ℝ] E) (x : E) : tick U 0 x = x := by
  rw [tick,zpow_zero]
  rfl

@[simp] theorem fixed_norm (U : E ≃ₗᵢ[ℝ] E) (i : ℤ) (x : E) :
    ‖tick U i x‖ = ‖x‖ := (U^i).norm_map x

theorem translate (U : E ≃ₗᵢ[ℝ] E) (i : ℤ) (x y : E) :
    inner ℝ (tick U i x) (tick U i y) = inner ℝ x y := (U^i).inner_map_map x y

theorem adjoint (U : E ≃ₗᵢ[ℝ] E) (i : ℤ) (x y : E) :
    inner ℝ x (tick U i y) = inner ℝ (tick U (-i) x) y := by
  rw [← translate U i (tick U (-i) x),← join,add_neg_cancel,origin]

theorem relative (U : E ≃ₗᵢ[ℝ] E) (i j : ℤ) (x y : E) :
    inner ℝ (tick U i x) (tick U j y) = inner ℝ x (tick U (j-i) y) := by
  rw [show tick U j y = tick U i (tick U (j-i) y) by rw [← join,add_sub_cancel],translate]

def silent (U : E ≃ₗᵢ[ℝ] E) (a b : E) : Prop :=
  ∀ j : ℤ, 0 < j → inner ℝ b (tick U j a) = 0

abbrev missed (U : E ≃ₗᵢ[ℝ] E) (a : E) := (span ℝ {y | ∃ j : ℤ, 0 < j ∧ tick U j a = y})ᗮ

def tail (U : E ≃ₗᵢ[ℝ] E) (a : E) := (missed U a)ᗮ

theorem missed_iff : b ∈ missed U a ↔ silent U a b := by
  rw [missed,mem_orthogonal']
  constructor
  · exact fun h j p => h _ (subset_span ⟨j,p,rfl⟩)
  intro h y hy
  induction hy using Submodule.span_induction with
  | mem t e =>
    obtain ⟨j,p,rfl⟩ := e
    exact h j p
  | zero => exact inner_zero_right _
  | add _ _ _ _ g d => rw [inner_add_right,g,d,add_zero]
  | smul _ _ _ g => rw [real_inner_smul_right,g,mul_zero]

theorem tail_iff : y ∈ tail U a ↔ ∀ b, silent U a b → inner ℝ b y = 0 := by
  rw [tail,mem_orthogonal]
  simp only [missed_iff]

theorem silent.shift (h : silent U a b) (p : 0 ≤ i) : silent U a (tick U (-i) b) := by
  intro j q
  rw [← adjoint,← join]
  exact h _ (add_pos_of_nonneg_of_pos p q)

theorem in_tail (p : 0 < i) : tick U i a ∈ tail U a :=
  tail_iff.mpr fun _ h => h i p

theorem tail_shift (h : y ∈ tail U a) (p : 0 ≤ i) : tick U i y ∈ tail U a := by
  apply tail_iff.mpr
  intro b s
  rw [adjoint]
  exact tail_iff.mp h _ (s.shift p)

end ClockFlow.Arrow
