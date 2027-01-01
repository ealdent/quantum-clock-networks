import OscillatorADMUniform
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Positive finite-rank smoothing on the torus, adapted to finitely many labels -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200

namespace Smoothing
open Set
open Classical

private abbrev period := 2 * Real.pi
def cell : Set Point := Icc 0 (fun _ => period)

/-- Reduce all labels at once, as in the torus variation argument. -/
theorem representative (x : Point) : ∃ y ∈ cell, ∀ f : R, eval y f = eval x f := by
  obtain ⟨a,ha⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x 0) 0).exists
  obtain ⟨b,hb⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x 1) 0).exists
  obtain ⟨c,hc⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (x 2) 0).exists
  rw [zero_add] at ha hb hc
  let y := x - a • (period • axis 0) - b • (period • axis 1) - c • (period • axis 2)
  refine ⟨y,?_,fun f => ?_⟩
  · have bounds (i : Fin 3) : y i ∈ Icc (0 : ℝ) period := by
      fin_cases i
      · simpa [y,axis,period,mul_comm] using Ico_subset_Icc_self ha
      · simpa [y,axis,period,mul_comm] using Ico_subset_Icc_self hb
      · simpa [y,axis,period,mul_comm] using Ico_subset_Icc_self hc
    exact ⟨fun i => (bounds i).1,fun i => (bounds i).2⟩
  · unfold y period
    exact ((periodic f 2).sub_zsmul_eq c).trans
      (((periodic f 1).sub_zsmul_eq b).trans ((periodic f 0).sub_zsmul_eq a))


/-- A smooth localizer in the coordinates given by the finite label family. -/
private def squareDist (s : Finset R) (x : Point) : R :=
  ∑ f ∈ s, (f - eval x f • (1:R)) ^ 2

private def bump (s : Finset R) (δ : ℝ) (x : Point) : R :=
  ⟨fun y => Real.smoothTransition (δ^2 - eval y (squareDist s x)),
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (smooth (squareDist s x))),
    fun i y => congrArg (fun r => Real.smoothTransition (δ^2 - r)) (periodic (squareDist s x) i y)⟩

private theorem bump_pos (s : Finset R) {δ : ℝ} (hd : 0 < δ) (x : Point) :
    0 < eval x (bump s δ x) := by
  apply Real.smoothTransition.pos_of_pos
  simp only [squareDist,map_sum,map_pow,map_sub,map_smul,map_one,smul_eq_mul,mul_one,sub_self,
    zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,sub_zero]
  positivity

private theorem bump_loc {s : Finset R} {δ : ℝ} (hd : 0 < δ) {x y : Point}
    (h : eval y (bump s δ x) ≠ 0) (f : R) (hf : f ∈ s) :
    |eval y f - eval x f| ≤ δ := by
  have a : eval y (squareDist s x) < δ^2 := by
    by_contra! hn
    exact h (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hn))
  simp only [squareDist,map_sum,map_pow,map_sub,map_smul,map_one,smul_eq_mul,mul_one] at a
  have b := Finset.single_le_sum (f := fun g : R => (eval y g - eval x g)^2)
    (fun _ _ => sq_nonneg _) hf
  exact (sq_le_sq₀ (abs_nonneg _) hd.le).mp ((sq_abs _).trans_le (b.trans a.le))

/-- Only coordinates in s are needed, so no chart or boundary convention
enters the normalization of the partition. -/
structure Cover (s : Finset R) (δ : ℝ) where
  centers : Finset Point
  weight : Point → R
  nonneg : ∀ x y, 0 ≤ eval y (weight x)
  positive : ∀ x, 0 < eval x (weight x)
  total : ∀ y, 0 < ∑ x ∈ centers, eval y (weight x)
  loc : ∀ x y, eval y (weight x) ≠ 0 → ∀ f ∈ s, |eval y f - eval x f| ≤ δ

theorem cover_exists (s : Finset R) {δ : ℝ} (hd : 0 < δ) : Nonempty (Cover s δ) := by
  let U (x : Point) := {y | 0 < eval y (bump s δ x)}
  have op (x : Point) : IsOpen (U x) :=
    isOpen_lt continuous_const (smooth (bump s δ x)).continuous
  have full : cell ⊆ ⋃ x, U x := fun y _ => mem_iUnion.mpr ⟨y,bump_pos s hd y⟩
  obtain ⟨T,hT⟩ := (show IsCompact cell from isCompact_Icc).elim_finite_subcover U op full
  have nn (x y : Point) : 0 ≤ eval y (bump s δ x) := Real.smoothTransition.nonneg _
  refine ⟨⟨T,bump s δ,nn,bump_pos s hd,?_,fun _ _ h f hf => bump_loc hd h f hf⟩⟩
  intro y
  obtain ⟨z,hz,e⟩ := representative y
  obtain ⟨x,hx,v⟩ := mem_iUnion₂.mp (hT hz)
  refine Finset.sum_pos' (fun i _ => nn i y) ⟨x,hx,?_⟩
  rw [←e]
  exact v

#print axioms representative
#print axioms cover_exists
end Smoothing
end ADM.Quantum.HalfFock.Oscillator.Approx
