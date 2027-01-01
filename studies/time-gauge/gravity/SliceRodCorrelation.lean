import SliceRodBase

/-! # The relative metric contrast equals a positive spatial structure function -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Rod
open Pair Quantum MeasureTheory
open scoped InnerProduct Real
open TorusSpace (Point axis)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open AntiWick (turn)
open AntiWick.Infinite (neutral Space End component operator operator_inner operator_norm
  operator_selfAdjoint AllMode analyze law weak_integrable)
open AntiWick.Infinite.Packet (circle circle_continuous circle_bound turn_continuous)
variable {s c a h t : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1800000
open NeutralPoint (value value_cont value_bounded pointFull_uniform mean mean_invariant
  evolved pathFull metric_turn point_eq_average)
open TorusSpace (R eval avg avg_one avg_translate translate eval_translate)
open AntiWick.Infinite (physical physical_selfAdjoint)
open AntiWick.Infinite.Packet (orbit orbit_bound orbit_continuous orbit_invariant)
open Plane (Arc Mean)
variable {i : I} {j : I} {c₀ r : ℝ}
local notation "J" => neutral.subtypeₗᵢ
open TorusSpace (translate_add translate_mul translate_smul translate_sub translate_translate
  translate_zero avg_pos_of_point eval_ext)
open NeutralPoint (Equivariant orbit_eval mean_cont orbit_value)
variable {x : Point} {q : R} {p : Labels → R} {L : ℝ}

/-- Shift-compatible, normalized linear response to a single component. -/
def density (L : ℝ) (q : R) : R := 1 + L • (q - (avg q) • (1:R))

theorem density_eval (L : ℝ) (q : R) (x : Point) :
    eval x (density L q) = 1 + L * (eval x q - avg q) := by
  simp [density,Algebra.smul_def]

theorem density_norm (L : ℝ) (q : R) : avg (density L q) = 1 := by
  simp [density,avg_one]

theorem density_shift (L : ℝ) (q : R) (x : Point) :
    density L (translate x q) = translate x (density L q) := by
  apply eval_ext
  intro y
  rw [eval_translate,density_eval,density_eval,avg_translate,eval_translate]

def correlate (L : ℝ) (q : R) (x : Point) :=
  avg (density L q * translate x q)

theorem correlate_eq (L : ℝ) (q : R) (x : Point) :
    correlate L q x = avg q + L * (avg (q * translate x q) - avg q * avg q) := by
  unfold correlate density
  rw [add_mul,one_mul,smul_mul_assoc,sub_mul,smul_mul_assoc,one_mul,
    map_add,map_smul,map_sub,map_smul,avg_translate]
  rfl

theorem contrast (L : ℝ) (q : R) (x : Point) :
    correlate L q 0 - correlate L q x =
      L/2 * avg ((q - translate x q) * (q - translate x q)) := by
  rw [correlate_eq,correlate_eq,translate_zero,sub_mul,mul_sub q,mul_sub (translate x q),
    mul_comm (translate x q) q,← translate_mul,map_sub,map_sub,map_sub,avg_translate]
  ring

theorem peak (hL : 0 ≤ L) (q : R) (x : Point) :
    correlate L q x ≤ correlate L q 0 := by
  apply sub_nonneg.mp
  rw [contrast]
  refine mul_nonneg (by positivity) ?_
  by_cases he : q = translate x q
  · rw [sub_eq_zero.mpr he,zero_mul,map_zero]
  obtain ⟨y,hy⟩ := not_forall.mp (mt eval_ext he)
  exact (avg_pos_of_point _ (fun y => by rw [map_mul]; exact mul_self_nonneg _) y
    (by rw [map_mul,map_sub]; exact mul_self_pos.mpr (sub_ne_zero.mpr hy))).le

theorem strict (hL : 0 < L) (h : eval x q ≠ eval 0 q) :
    correlate L q x < correlate L q 0 := by
  apply sub_pos.mp
  rw [contrast]
  refine mul_pos (by positivity) (avg_pos_of_point _ (fun y => ?_) 0 ?_)
  · rw [map_mul]
    exact mul_self_nonneg _
  · rw [map_mul,map_sub,eval_translate,zero_add]
    exact mul_self_pos.mpr (sub_ne_zero.mpr h.symm)
#print axioms density_eval
#print axioms density_norm
#print axioms density_shift
#print axioms correlate_eq
#print axioms contrast
#print axioms peak
#print axioms strict

end Rod

end ADM.Slice
