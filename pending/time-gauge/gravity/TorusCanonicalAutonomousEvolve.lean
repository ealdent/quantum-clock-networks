import TorusCanonicalAutonomousTransport
import TorusCanonicalAutonomousBits
/-! # A constant Hamiltonian runs the program from a blank counter -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

variable {ι κ : Type} [Fintype ι] {A : ι → Type} [∀ i, Fintype (A i)]
    {m : Program A κ} {V : Pathway A} {idx : ℕ → ι}
variable {d : ℕ}

def device {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (C : F →L[ℂ] F) (hC : IsSelfAdjoint C) : TorusUnitary.Path F :=
  ⟨fun _ => C,continuous_const,fun _ => hC⟩

def bend {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (C : F →L[ℂ] F) (hC : IsSelfAdjoint C) (t : ℝ) : F ≃ₗᵢ[ℂ] F :=
  (device C hC).evolve (1/2) 0 t

def runbook [Fintype κ] (m : Program A κ) (t : ℝ) : Book A ≃ₗᵢ[ℂ] Book A :=
  bend (constraint m) (constraint_self m) t

theorem spread_diff (V : Pathway A) (x : System) (u : ℝ → ι → ℂ) (u' : ι → ℂ) (t : ℝ)
    (hu : ∀ i, HasDerivAt (fun r => u r i) (u' i) t) :
    HasDerivAt (fun r => spread V x (u r)) (spread V x u') t := by
  let W := (PiLp.continuousLinearEquiv 2 ℝ (fun i => Bank (A i))).symm.toContinuousLinearMap
  have h : HasDerivAt (fun r i => u r i • V i x) (fun i => u' i • V i x) t :=
    hasDerivAt_pi.mpr fun i => (hu i).smul_const _
  exact W.hasFDerivAt.comp_hasDerivAt t h

omit [Fintype ι] in
theorem cube_schrodinger (hv : Solves m V) (h : Route m idx)
    (d : ℕ) (x : System) :
    let C := cube h d
    (device (constraint C) (constraint_self C)).Solves (1/2) Set.univ
      (fun r => spread (stages V idx d) x (programWave d r)) := by
  intro C t _
  change HasDerivAt _
    ((-Complex.I*((1/2:ℝ):ℂ)) • constraint (cube h d)
      (spread (stages V idx d) x (programWave d t))) t
  rw [cube_action hv]
  convert spread_diff (stages V idx d) x (programWave d)
    (fun S => -Complex.I * laplace (programWave d t) S) t (fun S => wave_diff d S t) using 1
  apply PiLp.ext
  intro S
  rw [PiLp.smul_apply,spread_at,spread_at,smul_smul]
  push_cast
  congr 1
  ring

omit [Fintype ι] in
theorem cube_evolves (hv : Solves m V) (h : Route m idx)
    (d : ℕ) (x : System) (t : ℝ) :
    runbook (cube h d) t (spread (stages V idx d) x (programWave d 0)) =
      spread (stages V idx d) x (programWave d t) :=
  TorusUnitary.Path.U_unique _ _ 0 t (cube_schrodinger hv h d x)

#print axioms spread_diff
#print axioms cube_schrodinger
#print axioms cube_evolves

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
