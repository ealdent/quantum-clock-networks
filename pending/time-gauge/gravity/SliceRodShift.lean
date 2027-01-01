import SliceRodCorrelation

/-! # Correlation as a translation-invariant reading of relative position -/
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

/-- Passing from the orbit action to each translate of a metric. -/
theorem shifted (hp : Equivariant p) (x : Point) :
    Equivariant (fun z => translate x (p z)) := by
  intro j b z
  dsimp
  rw [hp j,translate_translate,translate_translate,add_comm]

theorem centered (hp : Equivariant p) (L : ℝ) :
    Equivariant (fun z => density L (p z)) := by
  intro j b z
  dsimp
  rw [hp j,density_shift]

theorem pairing (hp : Equivariant p) (L : ℝ) (x : Point) :
    Equivariant (fun z => density L (p z) * translate x (p z)) := by
  intro j b z
  exact (congrArg₂ (· * ·) (centered hp L j b z) (shifted hp x j b z)).trans
    (translate_mul _ _ _).symm

theorem score_density (hp : Equivariant p) (L : ℝ) (x : Point) (z : Labels) :
    orbit (fun z => (1 + L * (eval 0 (p z) - avg (p z))) * eval x (p z)) z =
      correlate L (p z) x := by
  have he : (fun z => (1 + L * (eval 0 (p z) - avg (p z))) * eval x (p z)) =
      fun z => eval 0 (density L (p z) * translate x (p z)) := by
    funext y
    rw [map_mul,density_eval,eval_translate,zero_add]
  rw [he]
  exact orbit_eval (pairing hp L x) 0 z

theorem norm_density (hp : Equivariant p) (L : ℝ) (z : Labels) :
    orbit (fun z => 1 + L * (eval 0 (p z) - avg (p z))) z = 1 := by
  simp_rw [← density_eval]
  exact (orbit_eval (centered hp L) 0 z).trans (density_norm L (p z))
#print axioms shifted
#print axioms centered
#print axioms pairing
#print axioms score_density
#print axioms norm_density

end Rod

end ADM.Slice
