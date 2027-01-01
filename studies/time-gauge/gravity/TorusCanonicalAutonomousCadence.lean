import TorusCanonicalAutonomousIndex
/-! # Entry register granularity and common chart timetable -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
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
set_option maxHeartbeats 850000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g : ℕ → Reading a} {f : ℕ → ℕ → Reading a}


abbrev Preset (k : ℕ) := Fin (5*k/16+1)
def preset (a : ℝ) (k : ℕ) (j : Preset k) := -a/4 + tick a k * j.val

theorem preset_phase (ha : 0 < a) (hk : 0 < k) (j : Preset k) : Phase a (preset a k j) := by
  have hj : 16*(j.val:ℝ) ≤ 5*(k:ℝ) := by
    exact_mod_cast (by have := j.isLt; omega : 16*j.val ≤ 5*k)
  have hn := tick_pos ha hk
  have hh := mul_le_mul_of_nonneg_left hj hn.le
  have hu := run_length a hk
  unfold preset Phase
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩

theorem preset_line (ha : 0 < a) (j : Preset k) (i : ℕ) :
    line ha (preset a k j) k i = line ha (-a/4) k (j.val+i) := by
  apply Subtype.ext
  dsimp only [line,preset]
  rw [Nat.cast_add,mul_add,←add_assoc]

/-- One fixed menu represents every admissible real origin to within a beat.
This is a resolution guarantee, not equality of evolutions at rounded inputs. -/
theorem preset_cover (ha : 0 < a) (hk : 0 < k) {r : ℝ} (hr : Phase a r) :
    ∃ j : Preset k, preset a k j ≤ r ∧ r - preset a k j < tick a k := by
  let n := ⌊(r+a/4) / tick a k⌋₊
  have hi := tick_pos ha hk
  have h₀ : 0 ≤ r+a/4 := by linarith [hr.1]
  have h₁ : n * tick a k ≤ r+a/4 := (le_div_iff₀ hi).mp (Nat.floor_le (by positivity))
  have h₂ : r+a/4 < ((n:ℝ)+1) * tick a k := (div_lt_iff₀ hi).mp (Nat.lt_floor_add_one _)
  have hn : 16 * (n:ℝ) ≤ 5*k := le_of_mul_le_mul_right (by linarith [hr.2, run_length a hk]) hi
  have hn' : 16*n ≤ 5*k := by exact_mod_cast hn
  refine ⟨⟨n,by omega⟩,?_⟩
  dsimp only [preset]
  exact ⟨by linarith,by linarith⟩

/-- A lower bound for any finite menu that covers the continuous
range to one beat. No claim about general quantum programs. -/
theorem preset_lower (ha : 0 < a) (hk : 0 < k) {φ : Type} [Fintype φ]
    (θ : φ → ℝ) (hθ : ∀ x, Phase a x → ∃ i, |θ i - x| ≤ tick a k) :
    k/10 + 1 ≤ Fintype.card φ := by
  let j : Fin (k/10+1) → Preset k := fun n => ⟨3*n.val,by have := n.isLt; omega⟩
  choose idx bound using fun n => hθ (preset a k (j n)) (preset_phase ha hk _)
  have hi := tick_pos ha hk
  have less (m n : Fin (k/10+1)) (h : m < n) : θ (idx m) < θ (idx n) := by
    have hl := (abs_le.mp (bound m)).2
    have hr := (abs_le.mp (bound n)).1
    dsimp only [preset,j] at hl hr
    push_cast at hl hr
    have hj : (m.val:ℝ)+1 ≤ n.val := by exact_mod_cast (show m.val+1 ≤ n.val from h)
    linarith [mul_le_mul_of_nonneg_left hj hi.le]
  have hm : Function.Injective idx := by
    intro m n he
    rcases lt_trichotomy m n with h|h|h
    · exact False.elim ((less m n h).ne (congrArg θ he))
    · exact h
    · exact False.elim ((less n m h).ne (congrArg θ he.symm))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective idx hm

#print axioms preset_phase
#print axioms preset_line
#print axioms preset_cover
#print axioms preset_lower

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
