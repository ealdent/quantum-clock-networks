import TorusShortClock

/-! # One small-h threshold works for every retained wave set, including the empty one -/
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
open AntiWick.Infinite.Packet.Chart (canonical canonical_eq unitFrame quantumFrame scaled_op
  scaled_symbol rawQ_scale rawP_scale)
open Homogeneous (datum datum_eq)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ha : Window u a)

variable {p : ℝ} {g : Fin 5} {κ ν : ℝ} {q : ℝ → ↥neutral}

theorem choose_all (P : ℝ → Section → Prop)
    (hp : ∀ J : ℝ → Section, ∀ᶠ h in 𝓝[>] 0, P h (J h)) :
    ∀ᶠ h in 𝓝[>] 0, ∀ k, P h k := by
  classical
  have aux (h : ℝ) : ∃ k, P h k → ∀ i, P h i := by
    by_cases hh : ∀ k, P h k
    · exact ⟨none,fun _ => hh⟩
    push Not at hh
    obtain ⟨i,hi⟩ := hh
    exact ⟨i,fun h' => (hi h').elim⟩
  choose J hj using aux
  exact (hp J).mono fun h h' => hj h h'

def Checks (A : Path ↥neutral) (κ s ν h ε : ℝ) (q : ℝ → ↥neutral) :=
  let F : Family := fun _ => A
  Separates (first F κ s q h) (quarter F κ s q h) ν ∧
    ∀ v ∈ Icc 0 (halfPeriod ν), ‖pair F κ s q h v - reference ν v‖ ≤ ε

theorem checks {A : Family} (hc : Calibrated A κ s ν q) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] 0, Checks (A h) κ s ν h ε q :=
  hc.full.and (hc.limit _ (duration_pos hc.signal).le _ he)

theorem uniform_choice (hp : p ≠ 0) (ht : |p| ≤ a/4)
    (hv : u.H (s,0,0) < u.H (datum s g p)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] 0, ∀ k : Section,
      let A := choosePath b ρ ha (fun _ => k) h
      Checks A (-4/c) s (frequency u g p) h ε (shear ρ g p) ∧
        ∀ i : Fin 5, Checks (Choice.shift (frame b h) ρ a i A)
          (-4/c) s (frequency u g p) h ε (shear ρ g p) := by
  apply choose_all
  intro J
  obtain ⟨h1,h2⟩ := shared b ρ ha J hp ht hv
  have hm : ∀ᶠ h in 𝓝[>] 0, ∀ i : Fin 5,
      Checks (outside b ρ a i (choosePath b ρ ha J) h)
        (-4/c) s (frequency u g p) h ε (shear ρ g p) :=
    eventually_all.mpr fun i => checks (h2 i) he
  exact (checks h1 he).and hm

#print axioms choose_all
#print axioms uniform_choice

end ADM.Quantum.TorusAtlas.Clip.Short
