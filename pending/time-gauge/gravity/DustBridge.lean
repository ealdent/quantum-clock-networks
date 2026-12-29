import DustUnique
import DustUniform
import ADMDustEnergy

/-! # From the local constraints to a convergent physical time

The coefficients used in the Hilbert sum are the very same waves as
the homogeneous solution of every profile equation. The embedding is
defined only on the selected space of initial data. Uniform profiles
preserve it at every order.
-/
noncomputable section
namespace ADM.Quantum.Dust
open TorusSpace Wheeler DustEnergy
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

variable (u : Interaction) (Λ : ℝ) (μ : Band) (x : dustSector u Λ)

def dataHistory (T : R) := history u Λ T x.val

theorem data_invariant : Invariant x.val := by
  intro X
  rw [spatial_apply, dust_spatial, smul_zero]

theorem data_equations : Solution u Λ (dataHistory u Λ x) :=
  solution_history u Λ x.val (data_invariant u Λ x)

theorem data_unique {p : R → ℕ → Wave} (hp : Solution u Λ p) (hx : p 0 0 = x.val) :
    p = dataHistory u Λ x := by
  funext T
  rw [hp.classify, hx]
  rfl

theorem data_injective : Function.Injective (dataHistory u Λ) := by
  intro x y h
  apply Subtype.ext
  simpa only [dataHistory, history_zero] using congrFun (congrFun h 0) 0

theorem hamiltonian_power (n : ℕ) :
    ((dustHamiltonian u Λ ^ n) x).val = (H u Λ 1 ^ n) x.val := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ' (H u Λ 1), Module.End.mul_apply, dust_reduced,
      ih, Module.End.mul_apply]

def uniformData (t : ℝ) (n : ℕ) : dustSector u Λ :=
  (((-Complex.I * (t : ℂ)) ^ n) / (n.factorial : ℂ)) • ((dustHamiltonian u Λ ^ n) x)

theorem uniform_value (t : ℝ) (n : ℕ) :
    (uniformData u Λ x t n).val = dataHistory u Λ x (constR R t) n := by
  have he : constR R t = t • (1 : R) := by rw [Algebra.smul_def, mul_one]; rfl
  rw [dataHistory, he, history_scale, uniform_power, real_wave, smul_smul, uniformData,
    Submodule.coe_smul_of_tower, hamiltonian_power, mul_pow, Complex.ofReal_pow]
  congr 1
  ring

theorem uniform_mem (t : ℝ) (n : ℕ) :
    dataHistory u Λ x (constR R t) n ∈ dustSector u Λ :=
  (uniform_value u Λ x t n) ▸ (uniformData u Λ x t n).property

theorem uniform_converges (t : ℝ) :
    HasSum (fun n => dustEncode u Λ μ
      ⟨dataHistory u Λ x (constR R t) n, uniform_mem u Λ x t n⟩)
      (μ.evolve t (dustEncode u Λ μ x)) := by
  have he (n : ℕ) : (⟨dataHistory u Λ x (constR R t) n, uniform_mem u Λ x t n⟩ :
      dustSector u Λ) = uniformData u Λ x t n :=
    Subtype.ext (uniform_value u Λ x t n).symm
  simp only [he, uniformData, map_smul]
  exact dust_series u Λ μ x t

/-- A single joint solution with arbitrary nonzero cyclic datum, a
positive norm on that datum, and different rays at different times. -/
theorem physical_history (hx : x ≠ 0) :
    Solution u Λ (dataHistory u Λ x) ∧
    0 < (⟪dustEncode u Λ μ x, dustEncode u Λ μ x⟫_ℂ).re ∧
    μ.Solution (fun t => μ.evolve t (dustEncode u Λ μ x)) ∧
    (∀ t : ℝ, HasSum (fun n => dustEncode u Λ μ
      ⟨dataHistory u Λ x (constR R t) n, uniform_mem u Λ x t n⟩)
        (μ.evolve t (dustEncode u Λ μ x))) ∧
    (∀ s t : ℝ, s ≠ t → ¬ ∃ c : ℂ, μ.evolve s (dustEncode u Λ μ x) =
      c • μ.evolve t (dustEncode u Λ μ x)) := by
  have nz : dustEncode u Λ μ x ≠ 0 := fun h =>
    hx ((dust_encoding u Λ μ).1 (h.trans (map_zero _).symm))
  exact ⟨data_equations _ _ _, dust_positive _ _ _ _ hx,
    fun _ => μ.schrodinger _ _, uniform_converges _ _ _ _, fun _ _ e => μ.separate nz e⟩

#print axioms data_equations
#print axioms data_unique
#print axioms data_injective
#print axioms uniform_value
#print axioms uniform_mem
#print axioms uniform_converges
#print axioms physical_history
end ADM.Quantum.Dust
