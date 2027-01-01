import ADMDustWitness
import DustDynamics
import DustOrbit
import DustClock
import DustChoice

/-!
# A positive cyclic completion of the reduced unit-lapse ADM dynamics

This concerns only the span of H^n applied to the constant wave and
its completion in a chosen spectral measure. All the original spatial
generators vanish on that span. The normal with unit lapse is the
generator of evolution here, not a constraint imposed on these data.
-/

noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler DustEnergy
open scoped InnerProductSpace Polynomial
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

variable (u : Interaction) (Λ : ℝ) (B : Band)

abbrev dustSector := Cyclic (dustPower u Λ)

def dustHamiltonian : Module.End ℂ (dustSector u Λ) :=
  restricted (H u Λ 1) (dustPower_step u Λ)

def dustEncode : dustSector u Λ →ₗ[ℂ] B.Space :=
  encode B (dustPower_free u Λ)

theorem dust_spatial (X : Vec R) (x : dustSector u Λ) : D X x.val = 0 := by
  have h : dustSector u Λ ≤ LinearMap.ker (D X) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n,rfl⟩
    exact dustPower_spatial u Λ X n
  exact h x.property

theorem dust_reduced (x : dustSector u Λ) :
    (dustHamiltonian u Λ x).val = H u Λ 1 x.val := rfl

theorem dust_encoding : Function.Injective (dustEncode u Λ B) ∧ DenseRange (dustEncode u Λ B) :=
  ⟨encode_injective B (dustPower_free u Λ), encode_dense B (dustPower_free u Λ)⟩

theorem dust_encode_power (n : ℕ) :
    dustEncode u Λ B (power (dustPower u Λ) n) = B.realize (Polynomial.X ^ n) :=
  encode_power B (dustPower_free u Λ) n

theorem dust_seed :
    dustEncode u Λ B (power (dustPower u Λ) 0) = B.seed := by
  rw [dust_encode_power, pow_zero]
  rfl

theorem dust_positive (x : dustSector u Λ) (hx : x ≠ 0) :
    0 < (⟪dustEncode u Λ B x, dustEncode u Λ B x⟫_ℂ).re :=
  form_positive B (dustPower_free u Λ) x hx

theorem dust_intertwines (x : dustSector u Λ) :
    dustEncode u Λ B (dustHamiltonian u Λ x) = B.energy (dustEncode u Λ B x) :=
  intertwines B (dustPower_free u Λ) (H u Λ 1) (dustPower_step u Λ) x

/-- The bounded extension is unique for the chosen norm and encoding. -/
theorem dust_extension :
    ∃! A : B.Space →L[ℂ] B.Space, IsSelfAdjoint A ∧
      ∀ x, A (dustEncode u Λ B x) = dustEncode u Λ B (dustHamiltonian u Λ x) := by
  refine ⟨B.energy, ⟨B.energy_selfAdjoint, fun x => (dust_intertwines u Λ B x).symm⟩, ?_⟩
  intro A hA
  exact unique_extension B (dustPower_free u Λ) (H u Λ 1) (dustPower_step u Λ) A hA.2

theorem dust_energy_negative (x : dustSector u Λ) (hx : x ≠ 0) :
    (⟪dustEncode u Λ B x, dustEncode u Λ B (dustHamiltonian u Λ x)⟫_ℂ).re < 0 := by
  rw [dust_intertwines]
  exact B.energy_negative _ fun h => hx ((dust_encoding u Λ B).1 (h.trans (map_zero _).symm))

/-- A genuine convergent sum of represented original waves, at any real time. -/
theorem dust_series (x : dustSector u Λ) (t : ℝ) :
    HasSum (fun n : ℕ =>
      (((-Complex.I * (t : ℂ)) ^ n) / (n.factorial : ℂ)) •
        dustEncode u Λ B ((dustHamiltonian u Λ ^ n) x))
      (B.evolve t (dustEncode u Λ B x)) :=
  cyclic_series B (dustPower_free u Λ) (H u Λ 1) (dustPower_step u Λ) x t

/-- Every nonzero initial vector in the algebraic sector gives a unique
    strong history whose different times give different rays. -/
theorem dust_history (x : dustSector u Λ) (hx : x ≠ 0) :
    ∃! f : ℝ → B.Space, B.Solution f ∧ f 0 = dustEncode u Λ B x ∧
      ∀ s t, s ≠ t → ¬ ∃ z : ℂ, f s = z • f t := by
  have nz : dustEncode u Λ B x ≠ 0 :=
    fun h => hx ((dust_encoding u Λ B).1 (h.trans (map_zero _).symm))
  refine ⟨fun t => B.evolve t (dustEncode u Λ B x),
    ⟨fun t => B.schrodinger _ _, ?_, fun _ _ h => B.separate nz h⟩, ?_⟩
  · simp only [B.evolve_zero, ContinuousLinearMap.one_apply]
  · rintro f ⟨hf,h,_⟩
    funext t
    rw [(B.solution_iff f).mp hf t, h]

/-- The binary transition metric of the reduced history determines
    its real parameter up to origin, scale and reversal. -/
theorem dust_time (a b : ℝ) (hab : a < b) (hb : b < 0)
    (x : dustSector u Λ) (hx : x ≠ 0) {I : Type*} (t : I → ℝ) (bij : Function.Bijective t) :
    let L := Band.lebesgue a b hab hb
    let f := dustEncode u Λ L x
    (∃ k, Pace.Fits (fun i j => L.gap f (t i) (t j)) k t) ∧
    ∀ k (v : I → ℝ), Pace.Fits (fun i j => L.gap f (t i) (t j)) k v →
      ∃ c d : ℝ, d ≠ 0 ∧ ∀ i, v i = c + d * t i := by
  let L := Band.lebesgue a b hab hb
  have nz : dustEncode u Λ L x ≠ 0 :=
    fun h => hx ((dust_encoding u Λ L).1 (h.trans (map_zero _).symm))
  exact L.relative_time (Band.lebesgue_decays _ _ _ _) nz t bij

#print axioms dust_spatial
#print axioms dust_reduced
#print axioms dust_encoding
#print axioms dust_encode_power
#print axioms dust_seed
#print axioms dust_positive
#print axioms dust_intertwines
#print axioms dust_extension
#print axioms dust_energy_negative
#print axioms dust_series
#print axioms dust_history
#print axioms dust_time
end ADM.Quantum
