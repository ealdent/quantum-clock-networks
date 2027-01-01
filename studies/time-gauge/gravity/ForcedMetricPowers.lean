import ForcedMetric

/-! # All positive powers of one diagonal inverse component

One insertion raises the exponent by one. The coefficient never vanishes
at an integral exponent, including the step from volume to first power.
-/
noncomputable section
namespace ADM.Quantum.Forced
open TorusSpace Wheeler HJ
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 850000

private def direction (z : Q) (N : R) (i : I) : Symbol.Field R :=
  (N • (((half R)^2 * (g z).b i i) • (g z).q - selector i i), 0)

private theorem direction_sym (z : Q) (N : R) (i : I) : Sym (direction z N i).1 := by
  intro a b
  simp only [direction,Pi.smul_apply,Pi.sub_apply,(g z).sq a b,selector_sym i i a b]

private theorem direction_A (z : Q) (N : R) (i : I) :
    (kernel N).A z (region.mom z (diagInv i)) = pack (direction z N i) := by
  have e := entry_mom z 1 i i
  simp only [smearedEntry,map_one,one_mul,one_smul] at e
  rw [diagInv,e,kernel_A,unpack_pack,inverseP_action]
  rfl

private theorem rate_volume (z : Q) (N : R) (i : I) :
    region.velocity z metric.v (pack (direction z N i)) =
      (-1/8 : ℝ) • (N * (g z).v * (g z).b i i) := by
  rw [velocity_v,project_pack _ (direction_sym z N i),unpack_pack,Metric.dv,
    pair_both _ _ _ (g z).sb,both_act,sym_transpose (g z).sb,← act_assoc,
    (g z).inverse,delta_act]
  simp only [direction,scale_pair,sub_pair,(g z).trace_dim,pair_selector _ _ (g z).sb]
  apply eval_ext
  intro x
  simp only [map_mul,map_sub,map_pow,map_ofNat,map_smul,smul_eq_mul]
  rw [show eval x (half R) = 1 / 2 from rfl]
  ring

private theorem rate_inverse (z : Q) (N : R) (i : I) :
    region.velocity z (metric.b i i) (pack (direction z N i)) =
      (3/4 : ℝ) • (N * (g z).b i i ^ 2) := by
  rw [inverse_velocity,project_pack _ (direction_sym z N i),unpack_pack]
  simp only [direction,both_mul,both_sub,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,both_selector]
  rw [both_act,sym_transpose (g z).sb,← act_assoc,(g z).inverse,delta_act]
  apply eval_ext
  intro x
  simp only [map_mul,map_sub,map_pow,map_add,map_neg,map_smul,smul_eq_mul]
  rw [show eval x (half R) = 1 / 2 from rfl]
  ring

private theorem rate_power (z : Q) (N : R) (i : I) (n : ℕ) :
    region.velocity z (metric.v * metric.b i i ^ n) (pack (direction z N i)) =
      ((6*(n:ℝ)-1)/8) • (N * (g z).v * (g z).b i i ^ (n+1)) := by
  induction n with
  | zero =>
    simpa only [pow_zero,mul_one,Nat.cast_zero,mul_zero,zero_sub,Nat.zero_add,pow_one]
      using rate_volume z N i
  | succ n ih =>
    rw [pow_succ,← mul_assoc,Region.velocity_mul,ih,rate_inverse,read_b,map_mul,
      map_pow,read_v,read_b]
    apply eval_ext
    intro x
    simp only [map_mul,map_add,map_smul,map_pow,smul_eq_mul,Nat.cast_succ,pow_succ]
    ring

theorem gamma_diag_step (N : R) (i : I) (n : ℕ) :
    pairAt N (ofLabel (metric.v * metric.b i i ^ n)) (ofLabel (diagInv i)) =
      ((6*(n:ℝ)-1)/8) • ofLabel (smearedVolume N * metric.b i i ^ (n+1)) := by
  apply Subtype.ext
  funext z
  rw [pairAt_eval,momentumAt_label,momentumAt_label,Submodule.coe_smul_of_tower,
    Pi.smul_apply,ofLabel_eval]
  change pairing (region.mom z (metric.v * metric.b i i ^ n))
    ((kernel N).A z (region.mom z (diagInv i))) =
    _ • avg (region.read z (smearedVolume N * metric.b i i ^ (n+1)))
  rw [direction_A,← region.euler,rate_power,map_smul,smearedVolume,map_mul (region.read z),
    map_mul (region.read z),Region.read_const,read_v,map_pow (region.read z),read_b]

theorem step_ne_zero (n : ℕ) : (6*(n:ℝ)-1)/8 ≠ 0 := by
  cases n with
  | zero => norm_num
  | succ n =>
    rw [Nat.cast_succ]
    exact ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- A real linear space stable under the unit-lapse contraction and
containing the first power necessarily contains every positive power. -/
theorem all_powers (W : Submodule ℝ Integrated) (i : I)
    (hi : ofLabel (diagInv i) ∈ W)
    (hc : ∀ p ∈ W, pairAt 1 p (ofLabel (diagInv i)) ∈ W) (n : ℕ) :
    ofLabel (metric.v * metric.b i i ^ (n+1)) ∈ W := by
  induction n with
  | zero => simpa only [diagInv,Nat.zero_add,pow_one] using hi
  | succ n ih =>
    have h := hc _ ih
    rw [gamma_diag_step,smeared_one] at h
    have e := W.smul_mem ((6*((n+1:ℕ):ℝ)-1)/8)⁻¹ h
    rwa [smul_smul,inv_mul_cancel₀ (step_ne_zero _),one_smul] at e

/-- The wave-domain form needs only closure against the one selected
entry, whenever the first factor is an integrated atom. -/
theorem wave_powers (W : Submodule ℂ Wave) (i : I)
    (hi : atom (diagInv i) ∈ W)
    (hc : ∀ {a : L}, atom a ∈ W → atom (γ 1 a (diagInv i)) ∈ W) (n : ℕ) :
    atom (metric.v * metric.b i i ^ (n+1)) ∈ W := by
  let lift : Integrated →ₗ[ℝ] Wave :=
    { toFun := fun p => M p seed
      map_add' := fun p q => by rw [map_add,LinearMap.add_apply]
      map_smul' := fun c p => by rw [map_smul,LinearMap.smul_apply]; rfl }
  let V := Submodule.comap lift (W.restrictScalars ℝ)
  have entry (a : L) : ofLabel a ∈ V ↔ atom a ∈ W := by
    change M (ofLabel a) seed ∈ W ↔ atom a ∈ W
    rw [M_label,mult_seed]
  apply (entry _).mp
  refine all_powers V i ((entry _).mpr hi) ?_ n
  intro p hp
  obtain ⟨a,rfl⟩ := ofLabel_surjective p
  rw [pairAt_label]
  exact (entry _).mpr (hc ((entry _).mp hp))

#print axioms wave_powers
#print axioms gamma_diag_step
#print axioms step_ne_zero
#print axioms all_powers
end ADM.Quantum.Forced
