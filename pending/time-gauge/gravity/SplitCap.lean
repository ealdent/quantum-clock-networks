import SplitCapOperator
import SplitCapDynamics
import SplitRealization

/-! # Finite ADM quantum dynamics in the occupation Hilbert space -/
noncomputable section
namespace ADM.Split.Finite
open SplitWick TorusSpace Filter
open SplitWick.Wave.Cube (Frequency)
open SplitADM (Slot normal)
open Moment (CellPoly speed variance)
open scoped InnerProductSpace Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A


/-- The fixed space of square-summable normalized occupation amplitudes. -/
abbrev Space := Realization.H Frequency Slot

abbrev embed : CellPoly →ₗ[ℂ] Space := Realization.J Frequency Slot

theorem realizes : Recovery.Realizes embed := Realization.realizes _ _

/-- A single explicit family for each lapse and scalar subtraction. -/
def U (f : R) (e : ℕ → ℝ) := evolution embed f e

theorem generated (f : R) (e : ℕ → ℝ) : Recovery.Generates embed (normalCut f) e (U f e) :=
  generates realizes f e

theorem unitary (f : R) (e : ℕ → ℝ) (j : ℕ) : Slice.GroupLaw (U f e j) :=
  (generated f e).law j

theorem finite_hamiltonian (f : R) (j : ℕ) :
    IsSelfAdjoint (generator embed f j) ∧
    FiniteDimensional ℂ (LinearMap.range (generator embed f j).toLinearMap) ∧
    Module.finrank ℂ (LinearMap.range (generator embed f j).toLinearMap) ≤
      (FiniteCut.cutoff j).card :=
  ⟨generator_self realizes f j,generator_finite realizes f j,generator_rank realizes f j⟩

theorem ordered_moments (l m : List R) (u v : CellPoly) :
    Tendsto (fun j => ⟪operators embed l j (embed u),operators embed m j (embed v)⟫_ℂ)
      atTop (𝓝 (Moment.joint (l.reverse ++ m) * ⟪embed u,embed v⟫_ℂ)) :=
  operators_limit realizes l m u v

variable {f : R} {τ : ℕ → ℝ} {t : ℝ} {v : Space}

theorem fock_matrix (f : R) (e : ℕ → ℝ) (hτ : Tendsto τ atTop (𝓝 t))
    (x y : Space) :
    Tendsto (fun j => Recovery.phase (e j) (τ j/speed j) *
        ⟪x,U f e j (τ j/speed j) y⟫_ℂ) atTop
      (𝓝 ((Real.exp (-variance f*t^2/2):ℂ) * ⟪x,y⟫_ℂ)) :=
  matrix_element realizes f e hτ tendsto_const_nhds tendsto_const_nhds

theorem fock_survival (f : R) (e : ℕ → ℝ) (hτ : Tendsto τ atTop (𝓝 t)) (hv : ‖v‖ = 1) :
    Tendsto (fun j => ‖⟪v,U f e j (τ j/speed j) v⟫_ℂ‖^2)
      atTop (𝓝 (Real.exp (-variance f*t^2))) :=
  survival realizes f e hτ hv

theorem fock_average (hf : f ≠ 0) (e : ℕ → ℝ) (x : Space) {y : ℕ → Space}
    {C : ℝ} (hy : ∀ j, ‖y j‖ ≤ C) {a b : ℕ → ℝ}
    (hl : Tendsto (fun j => (b j-a j)*speed j) atTop atTop) :
    Tendsto (fun j => (∫ t in a j..b j, ‖⟪x,U f e j t (y j)⟫_ℂ‖^2) / (b j-a j))
      atTop (𝓝 0) :=
  probability_decay realizes hf e x hy hl

/-- Every fixed positive-length interval has vanishing integrated transition
probability for any fixed detector and any bounded sequence of initial states. -/
theorem integrated_probability (hf : f ≠ 0) (e : ℕ → ℝ) (x : Space)
    {y : ℕ → Space} {C : ℝ} (hy : ∀ j, ‖y j‖ ≤ C) {a b : ℝ} (hab : a < b) :
    Tendsto (fun j => ∫ t in a..b, ‖⟪x,U f e j t (y j)⟫_ℂ‖^2) atTop (𝓝 0) := by
  have h₁ := fock_average hf e x hy (a:=fun _ => a) (b:=fun _ => b)
    (Moment.speed_top.const_mul_atTop (sub_pos.mpr hab))
  simpa only [div_mul_cancel₀ _ (sub_pos.mpr hab).ne',zero_mul] using h₁.mul_const (b-a)

#print axioms Space
#print axioms embed
#print axioms realizes
#print axioms U
#print axioms generated
#print axioms unitary
#print axioms finite_hamiltonian
#print axioms ordered_moments
#print axioms fock_matrix
#print axioms fock_survival
#print axioms fock_average
#print axioms integrated_probability
end ADM.Split.Finite
