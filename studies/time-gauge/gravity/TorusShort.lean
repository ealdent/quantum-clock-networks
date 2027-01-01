import TorusShortUniformChoice

/-! # A physical short-time clock on either vacuum branch, and its sharp occupation order -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Short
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

variable {s c a : ℝ} {u : Atlas s c}

open Homogeneous (Clock datum clock_exists)
open AntiWick.Infinite.Packet.Chart (quantum_hbar)
open AntiWick.Infinite.Occupation (ModeBound)

theorem exact_rate (b : ScaleTT.Frame) {h : ℝ} (hh : 0 < h) (c : ℝ) :
    rate (frame b h) c = (-4/c)/h := by
  rw [rate,frame_eq _ hh,quantum_hbar]

/-- The initial momentum, the energy gap and the classical trajectory are
chosen before the widths and the spatial cutoffs. -/
theorem interior (ha : Window u a) (g : Fin 5) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (p τ : ℝ) (γ : ℝ → State),
      p ≠ 0 ∧ |p| < δ ∧ |p| < a/4 ∧ Clock u g p τ γ ∧
      u.H (s,0,0) < u.H (datum s g p) ∧
      ∀ (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (J : ℝ → Section),
        let A := choosePath b ρ ha J
        let ν := frequency u g p
        let q := shear ρ g p
        Calibrated A (-4/c) s ν q ∧
        ∀ i : Fin 5, Calibrated (outside b ρ a i A) (-4/c) s ν q := by
  have he := eventually_nhdsWithin_iff.mp (positive_gap u g)
  obtain ⟨r,hr,hg⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨p,τ,γ,hp,ht,hc⟩ := clock_exists u g
    (lt_min hδ (lt_min (by have := ha.pos; positivity : 0 < a/4) hr))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp ht
  obtain ⟨h3,h4⟩ := lt_min_iff.mp h2
  have hv : u.H (s,0,0) < u.H (datum s g p) := hg (a:=p)
    (by rw [Metric.mem_ball,Real.dist_eq,sub_zero]; exact h4) hp
  exact ⟨p,τ,γ,hp,h1,h3,hc,hv,fun b ρ J => shared b ρ ha J hp h3.le hv⟩

/-- Contrast in any norm-one test forces one of a finite list of mode
occupations above b/h. There is no upper bound on all other modes. -/
theorem expense (ha : Window u a) (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (J : ℝ → Section) {D ε : ℝ} (hD : 0 ≤ D) (he : 0 < ε) :
    ∃ (R : Finset AllMode) (m : ℝ), 0 < m ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ x : ↥neutral, ‖x‖ = 1 → ∀ v ∈ Icc 0 D, ∀ B : ↥neutral →L[ℂ] ↥neutral,
        ‖B‖ ≤ 1 → ε ≤ gap (choosePath b ρ ha J) (-4/c) s h v x B →
          ∃ i ∈ R, ¬ ModeBound x.val i (m/h) :=
  cost (stable b ρ ha J) (anchor_zero b ρ ha J) _ hD he

#print axioms exact_rate
#print axioms interior
#print axioms expense

end ADM.Quantum.TorusAtlas.Clip.Short
