import TorusParityCharacter

/-! # The outgoing parity equals either incoming parity on a neutral triangle -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.WaveParity
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open InsideWave Short WaveRead AntiWick.Infinite.Packet
variable {s c a d : ℝ} {u : Atlas s c} {i j k : Site} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

def OnTriangle (i j k : Site) (x : ↥neutral) : Prop :=
  ∀ μ : AllOcc, x.val μ ≠ 0 → ∀ l ∈ μ, l ∈ circular i j k

theorem linked (t : Triad i j k) {x : ↥neutral} (hx : OnTriangle i j k x) :
    parity k x = parity i x ∧ parity k x = parity j x := by
  obtain ⟨hij,hik,hjk⟩ := t.distinct
  constructor
  · obtain ⟨m,v,hi,hj,hk⟩ := first_turn t
    apply Subtype.ext
    apply lp.ext
    funext μ
    rw [entry,entry]
    by_cases h : x.val μ = 0
    · rw [h,mul_zero,mul_zero]
    congr 1
    apply sign_locked i k m v μ (by by_contra hn; exact h (x.property _ hn))
    intro l hl
    obtain ⟨r,e,rfl,hr⟩ := three_sites (hx μ h l hl)
    rw [flip_phase,flip_phase]
    rcases hr with rfl|rfl|rfl
    · rw [hi e]; simp [hik]
    · rw [hj e]; simp [hjk,hij.symm]
    · rw [hk e]; simp [hik.symm]
  · obtain ⟨m,v,hi,hj,hk⟩ := second_turn t
    apply Subtype.ext
    apply lp.ext
    funext μ
    rw [entry,entry]
    by_cases h : x.val μ = 0
    · rw [h,mul_zero,mul_zero]
    congr 1
    apply sign_locked j k m v μ (by by_contra hn; exact h (x.property _ hn))
    intro l hl
    obtain ⟨r,e,rfl,hr⟩ := three_sites (hx μ h l hl)
    rw [flip_phase,flip_phase]
    rcases hr with rfl|rfl|rfl
    · rw [hi e]; simp [hik,hij]
    · rw [hj e]; simp [hjk]
    · rw [hk e]; simp [hjk.symm]

#print axioms linked

end ADM.Quantum.TorusAtlas.Clip.WaveParity
