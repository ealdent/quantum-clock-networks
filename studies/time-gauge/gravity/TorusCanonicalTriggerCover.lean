import TorusCanonicalTriggerGrid
/-! # Coverage despite unknown scale, even for arbitrarily close fixed trigger levels -/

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

variable {θ : ℝ}

theorem coverage (ha : 0 < a) (hθ : Phase a θ) (hk : 2 ≤ k)
    (h₀ : 0 ≤ r.val) (hr : r.val ≤ a/10) (ht : t.val ≤ a/3)
    (hs : spacing a k < a/100) (hd : 3*spacing a k < t.val - r.val) :
    Windows r t (spacing a k) k (line ha θ k) (following ha θ k) := by
  have hh : 0 < k := by omega
  have hp := tick_pos ha hh
  have hz := run_length a hh
  have he : tick a k = spacing a k / 5 := rfl
  have hl := hθ.1
  have hu := hθ.2
  have hs₀ (i : ℕ) (hi : i < k) : (line ha θ k (i+1)).val ≤
      (line ha θ k i).val + spacing a k := by
    rw [line_val ha hθ hk (by omega),line_val ha hθ hk (by omega)]
    push_cast
    linarith
  have hs₁ (i : ℕ) (hi : i ≤ k) (j : ℕ) (hj : j < k) :
      (following ha θ k i (j+1)).val ≤ (following ha θ k i j).val + spacing a k := by
    rw [following_val ha hθ hk hi hj,following_val ha hθ hk hi hj.le]
    push_cast
    linarith
  have hm (i : ℕ) (hi : i ≤ k) (j l : ℕ) (hjl : j ≤ l) (hl : l ≤ k) :
      (following ha θ k i j).val ≤ (following ha θ k i l).val :=
    forward ha hθ hk (i:=i+1+j) (j:=i+1+l) (by omega) (by omega)
  refine ⟨⟨?_,?_,fun i j hij hj => forward ha hθ hk hij (by omega),hs₀⟩,
    fun i hi => (handoff ha hθ hk hi (Nat.zero_le k)).le, hm, ?_, ?_⟩
  · rw [line_val ha hθ hk (by omega)]
    simp only [Nat.cast_zero,mul_zero,add_zero]
    linarith
  · rw [line_val ha hθ hk (by omega)]
    linarith
  · intro i hi
    exact forward ha hθ hk (i:=i+1+k) (j:=k+1+k) (by omega) (by omega)
  · intro i hi hg
    have hn := abs_le.mp hg
    refine ⟨?_,?_,hm i hi.le,hs₁ i hi.le⟩
    · rw [following_val ha hθ hk hi.le (Nat.zero_le _)]
      simp only [Nat.cast_zero,mul_zero,add_zero]
      linarith
    · rw [following_val ha hθ hk hi.le le_rfl]
      linarith

theorem windows_eventually (R : Protocol P L Y) (ha : 0 < a)
    (h₀ : 0 ≤ r.val) (hr : r.val ≤ a/10) (ht : t.val ≤ a/3) (hd : r.val < t.val) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, 2 ≤ ticks R h ∧ ∀ θ, Phase a θ →
      Windows r t (spacing a (ticks R h)) (ticks R h)
        (line ha θ (ticks R h)) (following ha θ (ticks R h)) := by
  filter_upwards [(ticks_large R).eventually (eventually_ge_atTop 2),
    (spacing_small R).eventually (gt_mem_nhds (by positivity : 0 < a/100)),
    (spacing_small R).eventually (gt_mem_nhds (by linarith : 0 < (t.val-r.val)/3))]
    with h hk hs ht'
  exact ⟨hk,fun _ hθ => coverage ha hθ hk h₀ hr ht hs (by linarith)⟩

#print axioms coverage
#print axioms windows_eventually

end ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
