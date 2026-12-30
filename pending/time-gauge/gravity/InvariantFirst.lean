import InvariantBounds

/-! # Insensitivity of first-order probes

Even retaining every first field variation separately does not see
the order-one effect on the second-order operator. -/
noncomputable section
namespace ADM.Quantum.Invariant
open TorusSpace Wheeler HJ HJ.Oscillation
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000

variable (u : Interaction) (Λ : ℝ) (w : J → L) (p : Wave) {P : ℕ → Interaction}

theorem variation (a : L) (q : Wave) (z : Q) :
    (Calculus.D (region.shift w) (mult a q)).val z =
      -Complex.I * ((region.calculus.value z (region.along w a):ℂ) * q.val z) +
       (region.calculus.value z a:ℂ) * (Calculus.D (region.shift w) q).val z := by
  have h := LinearMap.congr_fun (shift_mult (region.shift w) a) q
  have he : mult ((region.shift w).S a) = mult (region.along w a) := by
    simpa only [weighted,map_one,one_mul] using shift_along w a 1
  rw [br_apply,LinearMap.smul_apply,he] at h
  rw [sub_eq_iff_eq_add.mp h,Submodule.coe_add,Pi.add_apply,mult_apply,
    Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,mult_apply]


theorem lift_first (h : Regular P) :
    Majorized (fun n z => (eps n:ℂ) *
      (Calculus.D (region.shift w) (liftPair u Λ (P n).val p)).val z) := by
  let A := energyDensity u Λ
  let B := metric.v
  have h₀ := (Majorized.const (-Complex.I)).mul
    ((h.along w A).mul ((h.value B).mul (Majorized.fixed p)))
  have h₁ := (h.value A).mul ((Majorized.const (-Complex.I)).mul
    ((h.along w B).mul (Majorized.fixed p)))
  have h₂ := (h.value A).mul ((h.value B).mul
    (eps_bound.mul (Majorized.fixed (Calculus.D (region.shift w) p))))
  simp only [liftPair,variation,mult_apply]
  convert (h₀.add h₁).add h₂ using 1
  funext n z
  dsimp only [A,B]
  rw [mul_comm (P n).val (energyDensity u Λ)]
  ring

theorem first_decay :
    Decays (fun n => Calculus.D (region.shift w) (perturb u Λ n p)) := by
  simp only [perturb,map_smul,map_sub,smul_sub]
  refine (Decays.of_bound ?_).sub (Decays.fixed _)
  simp only [insertPair,map_add,Submodule.coe_add,Pi.add_apply,mul_add]
  exact (lift_first u Λ w p cosine_regular).add (lift_first u Λ w p sine_regular)

#print axioms variation
#print axioms lift_first
#print axioms first_decay
end ADM.Quantum.Invariant
