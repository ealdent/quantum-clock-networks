import TorusCanonicalTriggerCost
/-! # One external mesh with unknown absolute origin and two adaptive starting indices -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
open Filter Set Successive
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.Tidal
open Smear (Profile)
open Measurement (epoch)
open Pair.Sample (IsPOVM ev ev_eq)
open Spectrum (ArrayClock Protocol displacement_pos)
open Spectrum.Spectator (SilentShift pairKick)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1800000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g f : ℕ → Reading a}

/-- Allowed actual phase at the first observation. Its width is independent
of how close together the requested display levels are. -/
def Phase (a θ : ℝ) : Prop := -a/4 ≤ θ ∧ θ ≤ -a/8

def tick (a : ℝ) (k : ℕ) := spacing a k / 5

def line (ha : 0 < a) (θ : ℝ) (k i : ℕ) : Reading a :=
  ⟨max (-a) (min a (θ + tick a k * i)),
    abs_le.mpr ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩⟩

/-- Begin monitoring the second threshold at the tick immediately after
the first stop. The chosen index depends on the recorded first passage. -/
def following (ha : 0 < a) (θ : ℝ) (k i j : ℕ) : Reading a := line ha θ k (i+1+j)

variable {θ : ℝ}

theorem tick_pos (ha : 0 < a) (hk : 0 < k) : 0 < tick a k := by
  unfold tick spacing
  positivity

theorem run_length (a : ℝ) (hk : 0 < k) : tick a k * k = 2*a/5 := by
  have hk' : (k:ℝ) ≠ 0 := by positivity
  unfold tick spacing
  field_simp

theorem line_val (ha : 0 < a) (hθ : Phase a θ) (hk : 2 ≤ k)
    {i : ℕ} (hi : i ≤ 2*k+1) :
    (line ha θ k i).val = θ + tick a k * i := by
  have hn : 0 < k := by omega
  have hp := tick_pos ha hn
  have hz := run_length a hn
  have hu : (i:ℝ) ≤ 2*k+1 := by exact_mod_cast hi
  have hh : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have hb := mul_le_mul_of_nonneg_left hu hp.le
  have hb' := mul_le_mul_of_nonneg_left hh hp.le
  rcases hθ with ⟨h₁,h₂⟩
  have hlo : -a ≤ θ + tick a k * i := by linarith [show 0 ≤ tick a k * i by positivity]
  have hhi : θ + tick a k * i ≤ a := by linarith
  exact (congrArg (max (-a)) (min_eq_right hhi)).trans (max_eq_right hlo)

theorem following_val (ha : 0 < a) (hθ : Phase a θ) (hk : 2 ≤ k)
    {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    (following ha θ k i j).val = (line ha θ k i).val + tick a k + tick a k * j := by
  rw [following,line_val ha hθ hk (by omega),line_val ha hθ hk (by omega)]
  push_cast
  ring

theorem forward (ha : 0 < a) (hθ : Phase a θ) (hk : 2 ≤ k)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2*k+1) :
    (line ha θ k i).val ≤ (line ha θ k j).val := by
  rw [line_val ha hθ hk (hij.trans hj),line_val ha hθ hk hj]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast hij)
    (tick_pos ha (by omega : 0 < k)).le)

theorem handoff (ha : 0 < a) (hθ : Phase a θ) (hk : 2 ≤ k)
    {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    (line ha θ k i).val < (following ha θ k i j).val := by
  rw [following_val ha hθ hk hi hj]
  have hp := tick_pos ha (by omega : 0 < k)
  exact lt_add_of_pos_right _ (by positivity : 0 < tick a k) |>.trans_le
    (le_add_of_nonneg_right (by positivity))

#print axioms tick_pos
#print axioms run_length
#print axioms line_val
#print axioms following_val
#print axioms forward
#print axioms handoff

end ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
