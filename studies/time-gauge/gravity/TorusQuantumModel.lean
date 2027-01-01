import BargmannSpeed
import TorusQuantum
import ScaleTTWidth

/-! # Quantizing the scale constraint on the zero-momentum sector -/
noncomputable section
namespace ADM.Quantum.TorusQuantum
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open ScaleQuantum Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 970000

variable {S T : Finset Site} {s c r : ℝ}
variable (b : ScaleTT.Frame) (ρ : Width) (hc : c ≠ 0)

/-- The symplectic normalization is fixed by the pullback of the ADM
one-form. The evolution parameter is log scale, with either sign of c. -/
def model (S : Finset Site) : Model (Mode S) where
  charge := momentum
  empty := momentum_zero
  H := globalMatrix b ρ hc S
  smooth := global_smooth b ρ hc S
  symmetric := global_hermitian b ρ hc S
  sector := global_sector b ρ hc S
  rate := (-4 / c) / b.hbar
  moving := div_ne_zero (div_ne_zero (by norm_num) hc) b.hbar_pos.ne'

def wave (μ : ScaleTT.Occ S) : Occ S := μ.map Sum.inr

@[simp] theorem wave_card (μ : ScaleTT.Occ S) : (wave μ).card = μ.card :=
  Multiset.card_map ..

theorem pure_wave (v : LatticeChart.Chart S r c) (μ : ScaleTT.Occ S) :
    (model b ρ hc S).H r (wave μ) 0 = ScaleTT.matrix b v r μ 0 :=
  global_wave b ρ hc v μ 0

/-- A nonnegative lower bound in the wave sector survives both the
inclusion of all five shear degrees of freedom and the neutral projection. -/
theorem wave_detects {N : ℕ} (v : LatticeChart.Chart S r c) (μ : ScaleTT.Occ S)
    (hm : 0 < μ.card) (hN : μ.card ≤ N) {C : ℝ} (hC : 0 < C)
    (h : C ≤ ‖ScaleTT.matrix b v r μ 0‖^2) :
    ∃ p : (model b ρ hc S).Basis N, p.val = wave μ ∧ p ≠ (model b ρ hc S).vacuum N ∧
      (model b ρ hc S).Reads r p ∧
      (model b ρ hc S).rate^2 * C ≤ (model b ρ hc S).response r p := by
  rw [← pure_wave b ρ hc] at h
  have hn : wave μ ≠ 0 := by
    intro he
    rw [← wave_card μ,he,Multiset.card_zero] at hm
    exact lt_irrefl _ hm
  have h0 : (model b ρ hc S).H r (wave μ) 0 ≠ 0 := by
    intro he
    rw [he,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h
    exact hC.not_ge h
  obtain ⟨p,hp,hpv,hd,he,_⟩ :=
    (model b ρ hc S).detects (by rwa [wave_card]) hn h0 (n := N)
  exact ⟨p,hp,hpv,hd,he.symm ▸ mul_le_mul_of_nonneg_left h (sq_nonneg _)⟩

#print axioms pure_wave
#print axioms wave_detects

end ADM.Quantum.TorusQuantum
