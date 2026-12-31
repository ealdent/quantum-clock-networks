import SliceFluxCost

/-! # One finite-strength experiment for unequal proper clocks or expansion parameters -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
open Osgood.Quadratic.Canonical.Trials
open Tidal.Fock (Space)
variable {c d : ℝ} {T U τ σ : R} {s : Setting}

theorem Setting.pair_budget
    {a b δ e : ℝ} {n : ℕ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hp : |a - s.prob c T| ≤ δ) (hq : |b - s.prob d U| ≤ δ)
    (hδ : δ < |s.prob c T - s.prob d U| / 2) (hn : 0 < n) (he : 0 < e)
    (hsize : Real.log (4/e) ≤ 2 * (n:ℝ) * (|s.prob c T - s.prob d U|/2 - δ)^2) :
    risk (coin a) (@defeat (s.prob c T) (s.prob d U) n) ≤ e ∧
    risk (coin b) (@defeat (s.prob d U) (s.prob c T) n) ≤ e := by
  refine ⟨cost_upper ha hp hδ hn he hsize, cost_upper hb hq ?_ hn he ?_⟩
  · rwa [abs_sub_comm]
  rwa [abs_sub_comm]

/-- The test is chosen for the pair and is valid for every normalized
    radiation input. The size bound in pair_budget permits a calibration
    error smaller than half the probability gap. -/
theorem finite_experiment (h : Spacelike (conformal c τ)) (g : Spacelike (conformal d σ))
    (hne : ¬ (c = d ∧ τ = σ)) (N : ℕ) :
    ∃ s : Setting, N ≤ s.width ∧ N ≤ s.first ∧ N ≤ s.second ∧
      s.Works c (conformal c τ) ∧ s.Works d (conformal d σ) ∧
      s.prob c (conformal c τ) ≠ s.prob d (conformal d σ) ∧
      ∀ {V : R} (k : Spacelike V) {x y : Space}, ‖x‖ = 1 → ‖y‖ = 1 →
        signal k x c (conformal c τ) s.bandBit s.phaseBit s.atMark s.width s.first s.second ≠
        signal k y d (conformal d σ) s.bandBit s.phaseBit s.atMark s.width s.first s.second := by
  have hn : ¬ (c = d ∧ conformal c τ = conformal d σ) := by
    rintro ⟨rfl,ht⟩
    exact hne ⟨rfl,time_injective c ht⟩
  obtain ⟨s,hw,ha,hb,hp,hq,hs⟩ := separating_setting
    ⟨h,reciprocalScale_pos c τ⟩ ⟨g,reciprocalScale_pos d σ⟩ hn N
  refine ⟨s,hw,ha,hb,hp,hq,hs,?_⟩
  intro V k x y hx hy
  rwa [hp.readout k hx,hq.readout k hy]
#print axioms Setting.pair_budget
#print axioms finite_experiment

end ADM.Slice.GraphFlux.ProperNormal
