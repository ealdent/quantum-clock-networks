import TorusCanonicalModeExpense

/-! # Fit the common preparation and the whole protocol to a prescribed budget -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open scoped Real Topology InnerProductSpace ComplexConjugate
open ADM.Slice (X)
open ADM.Slice.WaveSharp (Momentum angle phase phase_norm phase_neg phase_add)
open ADM.Slice.Tidal
open Smear (Profile)
open Scalar (omega)
open Fock (ground embed)
open Fock.Pulse (U U_norm U_zero U_deriv localUnitary localUnitary_shift)
open Apparatus (mean mean_eq)
open Measurement (epoch)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1300000
variable {δ δ' s c a radius ν : ℝ} {p : Profile δ} {b : Slot}

variable {q : Profile δ'} {d : Slot}
variable (F : Line q d ν)

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {J : Reserve E} {D : Layout J} {u₀ : Atlas s c}
  {w : Window u₀ a} {ρ : TorusQuantum.Width} {P : Apparatus ρ w D}
  {β : ScaleTT.Frame} {L : ArrayClock p b s c a}
  {G : Geometry L.scan q radius} (R : Protocol P L (family G.line))


open AntiWick.Infinite (AllMode AllOcc neutral End)
open TorusAtlas.Clip.Boundary (particles particles_dense)
open Pair.Sample (ev IsPOVM)
open scoped Classical
/-- The budget controls every occupied basis coefficient, for all inputs
    simultaneously. The convergence rate can depend on the chosen price. -/
def budget (price : Expense) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ (u : ℂ × ℂ) μ,
    (prepare R u h).val μ ≠ 0 →
    |h * price (P.level h) (P.degree h) (P.band h) (R.cutoff h) (R.size h) (R.steps h) μ| < ε

theorem affordable_code (ρ : TorusQuantum.Width) (w : Window u₀ a) (D : Layout J)
    (L : ArrayClock p b s c a) (G : Geometry L.scan q radius)
    (hc : c ≠ 0) (price : Expense) :
    ∃ (P : Apparatus ρ w D) (R : Protocol P L (family G.line)), budget R price := by
  choose B hb using finite_bill G.line D L price
  obtain ⟨i,j,k,hs,hp⟩ := Stationary.bank_expenses ρ w J D.labels D.sites D.captures B
  let P : Apparatus ρ w D := ⟨i,j,k,hs⟩
  obtain ⟨R,_⟩ := protocol_exists P L hc (family_compact G.line) (fun _ _ _ => 0)
  refine ⟨P,R,fun ε he => ?_⟩
  filter_upwards [R.order,Metric.tendsto_nhds.mp hp ε he] with h ho hε u μ hμ
  rw [Real.dist_eq,sub_zero,abs_mul] at hε
  rw [abs_mul]
  have hm := ho.2.1.trans ho.2.2
  have hx := hb (P.level h) (P.degree h) (P.band h) (R.steps h) (R.size h) (R.cutoff h)
    (ho.1.trans hm) hm ho.2.2 u μ hμ
  exact (mul_le_mul_of_nonneg_left (hx.trans (le_abs_self _)) (abs_nonneg h)).trans_lt hε

#print axioms affordable_code

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
