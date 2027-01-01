import HJHessian

/-! # Second variation of the kinetic pairing at a common critical point

Both momenta vanish so the only surviving terms differentiate the two
momenta once each. We first do the calculation with local fields and
then descend it to the space of integrated functionals.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 750000

private def componentChange (w : Fields J) (p : J → L) (j : J) : L :=
  region.linearChange w (p j)

private theorem change_eval (z : Q) (w : Fields J) (p : J → L) :
    region.atPoint z (componentChange w p) = region.fieldD z p w :=
  funext fun j => region.read_change z w (p j)

private theorem fieldPair_second (z : Q) (p r : J → L) (v w : Fields J)
    (hp : region.atPoint z p = 0) (hr : region.atPoint z r = 0) :
    pairing (region.hess z (region.localPair p r) v) w =
      pairing (region.fieldD z p w) (region.fieldD z r v) +
      pairing (region.fieldD z p v) (region.fieldD z r w) := by
  have h := region.second_var z (region.localPair p r) v w
  simp_rw [Region.mom_localPair, ← change_eval] at h
  have d := (region.field_pair_deriv z (componentChange w p) r v).add
    (region.field_pair_deriv z p (componentChange w r) v)
  rw [hp, hr, map_zero, map_zero, LinearMap.zero_apply, zero_add, add_zero,
    change_eval, change_eval] at d
  exact h.unique d

private theorem kernel_delta_zero (N : R) (z : Q) (v : Fields J) :
    (kernel N).dA z v 0 = 0 := by
  change packLinear (Symbol.dALinear (g z) N (unpack (project region.flip v))
    (unpackLinear 0)) = 0
  rw [map_zero, map_zero, map_zero]

theorem momentumAt_pair_zero (N : R) (z : Q) (A B : Integrated)
    (ha : momentumAt z A = 0) (hb : momentumAt z B = 0) :
    momentumAt z (pairAt N A B) = 0 := by
  obtain ⟨a,rfl⟩ := ofLabel_surjective A
  obtain ⟨b,rfl⟩ := ofLabel_surjective B
  rw [momentumAt_label] at ha hb
  rw [pairAt_label, momentumAt_label]
  apply region.calculus.separates
  intro v
  rw [γ, (normal (Interaction.const 0) 0 N).diff, ha, hb]
  simp only [normal, Region.normal_dA, map_zero, LinearMap.zero_apply, zero_add]

/-- The full vector identity for every configuration, lapse and direction. -/
theorem hessianAt_pair (N : R) (z : Q) (A B : Integrated)
    (ha : momentumAt z A = 0) (hb : momentumAt z B = 0) (v : Fields J) :
    hessianAt z (pairAt N A B) v =
      hessianAt z A ((kernel N).A z (hessianAt z B v)) +
      hessianAt z B ((kernel N).A z (hessianAt z A v)) := by
  obtain ⟨a,rfl⟩ := ofLabel_surjective A
  obtain ⟨b,rfl⟩ := ofLabel_surjective B
  rw [momentumAt_label] at ha hb
  change region.atPoint z (region.momenta a) = 0 at ha
  change region.atPoint z (region.momenta b) = 0 at hb
  rw [pairAt_label, hessianAt_label, hessianAt_label, hessianAt_label]
  apply region.calculus.separate
  intro w
  rw [map_add, LinearMap.add_apply, region.calculus.symm z a, region.calculus.symm z b]
  change pairing (region.hess z (region.localPair (region.momenta a)
    ((kernel N).act (region.momenta b))) v) w =
    pairing (region.hess z a w) ((kernel N).A z (region.hess z b v)) +
    pairing (region.hess z b w) ((kernel N).A z (region.hess z a v))
  rw [fieldPair_second z _ _ v w ha (by rw [(kernel N).read, hb, map_zero]),
    (kernel N).diff, (kernel N).diff, hb, kernel_delta_zero, kernel_delta_zero,
    zero_add, zero_add, (kernel N).sym z _ (region.fieldD z (region.momenta b) w)]
  rfl

/-- On scalar fields the unit-lapse kinetic map is exactly half the
identity at the flat configuration with zero scalar. -/
theorem kernel_flat_scalar (f : R) :
    (kernel 1).A (flat 0) (pack (0,f)) = (1/2:ℝ) • pack (0,f) := by
  have hv : (g (flat 0)).v = 1 := by
    apply eval_ext
    intro x
    change Real.sqrt (eval x (det (delta : Tensor R))) = eval x 1
    simp [det, delta]
  have hw := (g (flat 0)).volume
  rw [hv, one_mul] at hw
  rw [kernel_A, unpack_pack, ← packLinear_apply, ← packLinear_apply, ← map_smul]
  apply congrArg packLinear
  rw [Symbol.A_eq, hw, one_mul, one_mul, mul_one]
  apply Prod.ext
  · simp only [Symbol.K, both_act, zero_act, act_zero, ADM.pair_zero, mul_zero, zero_smul,
      sub_zero, Prod.smul_fst, smul_zero]
  · exact (Algebra.smul_def (1/2:ℝ) f).symm

/-- Common scalar Hessian eigenvectors are preserved and their two
eigenvalues multiply. -/
theorem hessianAt_pair_flat (f : R) (A B : Integrated) (α β : ℝ)
    (ha : momentumAt (flat 0) A = 0) (hb : momentumAt (flat 0) B = 0)
    (ea : hessianAt (flat 0) A (pack (0,f)) = α • pack (0,f))
    (eb : hessianAt (flat 0) B (pack (0,f)) = β • pack (0,f)) :
    hessianAt (flat 0) (pairAt 1 A B) (pack (0,f)) = (α*β) • pack (0,f) := by
  rw [hessianAt_pair 1 (flat 0) A B ha hb]
  simp only [ea, eb, map_smul, kernel_flat_scalar, smul_smul, ← add_smul]
  congr 1
  ring

#print axioms momentumAt_pair_zero
#print axioms hessianAt_pair
#print axioms kernel_flat_scalar
#print axioms hessianAt_pair_flat
end ADM.Quantum.HJ
