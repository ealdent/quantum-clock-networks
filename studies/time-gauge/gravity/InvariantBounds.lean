import InvariantExpansion

/-! # A vanishing input and an order-one output on every polynomial

The same estimates apply to any fixed potential in the normal operator.
All constants are independent of the scalar frequency. -/
noncomputable section
namespace ADM.Quantum.Invariant
open TorusSpace Wheeler HJ HJ.Oscillation
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000

variable (u : Interaction) (Λ : ℝ) (N : R) (p : Wave) {P : ℕ → Interaction}

theorem lift_control (h : Regular P) :
    Majorized (fun n z => (liftPair u Λ (P n).val p).val z) := by
  simp only [liftPair,mult_apply,mul_comm (Interaction.val _) (energyDensity u Λ)]
  exact (h.value _).mul ((h.value _).mul (Majorized.fixed p))

theorem insert_control :
    Majorized (fun n z => (insertPair u Λ n p).val z) :=
  (lift_control u Λ p cosine_regular).add (lift_control u Λ p sine_regular)

theorem perturb_decay : Decays (fun n => perturb u Λ n p) := by
  simp only [perturb,smul_sub]
  exact (Decays.of_bounded (insert_control u Λ p)).sub (Decays.fixed _)

theorem potential_decay (a : L) :
    Decays (fun n => mult a (perturb u Λ n p)) := by
  simp only [perturb,map_smul,map_sub,smul_sub]
  refine (Decays.of_bounded ?_).sub (Decays.fixed _)
  simp only [mult_apply,← atom_apply]
  exact (Majorized.fixed (atom a)).mul (insert_control u Λ p)

theorem rest_control (h : Regular P) :
    Majorized (fun n z => (eps n:ℂ) * (rest u Λ N (P n).val p).val z) := by
  have h₁ := (h.value metric.v).mul (h.commutator N (energyDensity u Λ) p)
  have h₂ := (h.value (energyDensity u Λ)).mul (h.commutator N metric.v p)
  have h₃ := eps_bound.mul (lift_control u Λ (gravK N p) h)
  simp only [rest,Submodule.coe_add,Pi.add_apply,mult_apply]
  convert (h₁.add h₂).add h₃ using 1
  funext n z
  rw [mul_comm (P n).val (energyDensity u Λ)]
  ring

theorem remainder_decay : Decays (fun n => remainder u Λ N n p) := by
  simp only [remainder,smul_sub]
  refine (Decays.of_bound ?_).sub (Decays.fixed _)
  simp only [leftover,Submodule.coe_add,Pi.add_apply,mul_add]
  exact (rest_control u Λ N p cosine_regular).add (rest_control u Λ N p sine_regular)

#print axioms perturb_decay
#print axioms potential_decay
#print axioms rest_control
#print axioms remainder_decay
end ADM.Quantum.Invariant
