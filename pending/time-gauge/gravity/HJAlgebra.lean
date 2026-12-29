import HJQuantum

/-!
# The normal brackets with a formal gradient coefficient

These are complex-linear endomorphisms of the whole ADM polynomial
wave space. All lapse and shift descriptors are arbitrary and prescribed.
The shift returned by the normal bracket remains metric dependent.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 185000
set_option maxHeartbeats 950000

section Commutators
variable (A B C E : Module.End ℂ Wave) (z : ℂ)

private theorem skew : br A B = -br B A := by
  apply LinearMap.ext
  intro p
  rw [br_apply, LinearMap.neg_apply, br_apply, neg_sub]

private theorem add_l : br (A+B) C = br A C + br B C := by
  simp only [br, add_mul, mul_add]
  abel

private theorem add_r : br A (B+C) = br A B + br A C := by
  simp only [br, add_mul, mul_add]
  abel

private theorem scale_r : br A (z • B) = z • br A B :=
  HJExp.br_scale A B z

private theorem scale_l : br (z • A) B = z • br A B := by
  apply LinearMap.ext
  intro p
  rw [br_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    br_apply, smul_sub]

private theorem zero_l : br 0 A = 0 := by
  rw [br, zero_mul, mul_zero]
  abel

private theorem zero_r : br A 0 = 0 := by
  rw [br, zero_mul, mul_zero]
  abel

private theorem right_jacobi :
    br (br A B) C = br (br A C) B + br A (br B C) := by
  apply LinearMap.ext
  intro p
  simp only [br_apply, LinearMap.add_apply, map_sub]
  abel

private theorem left_jacobi :
    br A (br B C) = br (br A B) C + br B (br A C) := by
  apply LinearMap.ext
  intro p
  simp only [br_apply, LinearMap.add_apply, map_sub]
  abel

private theorem expand_pair :
    br (A + z • C) (B + z • E) =
      br A B + z • (br A E + br C B) + z • z • br C E := by
  simp only [add_l, add_r, scale_l, scale_r, smul_add]
  abel

private theorem expand_comm (he : br C E = 0) :
    br (A+C) (B+E) = br A B + (br A E + br C B) := by
  rw [add_l, add_r, add_r, he, add_zero, add_assoc]

private theorem cancel_left {F G K : Module.End ℂ Wave} (h : F + G = F + K) : G = K := by
  apply LinearMap.ext
  intro p
  have e := LinearMap.congr_fun h p
  rw [LinearMap.add_apply, LinearMap.add_apply] at e
  exact add_left_cancel e

end Commutators

variable (N Lp : R) (X : Vec R) (c : ℝ) (x : ℂ)

private theorem no_gradient (z : Q) : region.calculus.momentum z 0 = 0 := by
  rw [← momentumAt_label, map_zero, map_zero]

/-- With both multiplication potentials omitted the kinetic operators commute. -/
theorem gravK_comm : br (gravK N) (gravK Lp) = 0 := by
  have hc (z : Q) (a : L) :
      2 * (region.calculus.pair (region.calculus.momentum z 0)
        ((kernel Lp).A z (region.calculus.momentum z a)) -
        region.calculus.pair (region.calculus.momentum z 0)
        ((kernel N).A z (region.calculus.momentum z a))) =
        region.calculus.pair (region.calculus.momentum z a) ((deform 0 0).X z) := by
    have e := cross (.const 0) 0 0 0 z a
    rw [sub_self, mul_zero] at e
    rw [no_gradient, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, sub_zero, mul_zero]
    exact e
  have eq := Calculus.HH region.locality (region.normal (kernel N) 0)
    (region.normal (kernel Lp) 0) (deform 0 0) (highest_order (.const 0) 0 N Lp) hc
  refine eq.trans ((HH (.const 0) 0 0 0).symm.trans ?_)
  apply LinearMap.ext
  intro p
  rw [LinearMap.sub_apply, sub_self, LinearMap.zero_apply]

theorem D_gravK : br (D X) (gravK N) = Complex.I • gravK (chart.dir X N) := by
  refine Calculus.DH region.locality (tangent X) (region.normal (kernel N) 0)
    (region.normal (kernel (chart.dir X N)) 0) (kinetic_transport (.const 0) 0 N X) ?_
  intro z
  rw [Region.normal_U, Region.normal_U, no_gradient, map_zero, LinearMap.zero_apply,
    value_zero, neg_zero]

private theorem H0 : H (.const 0) 0 N = gravK N + M (curvature N) := by
  rw [H_base, curvature, M_label]

theorem D_curvature : br (D X) (M (curvature N)) =
    Complex.I • M (curvature (chart.dir X N)) := by
  have e : br (D X) (H (.const 0) 0 N) = Complex.I • H (.const 0) 0 (chart.dir X N) :=
    DH _ _ _ _
  rw [H0, H0, add_r, D_gravK, smul_add] at e
  exact cancel_left e

theorem gravK_curvature : br (gravK N) (M (curvature Lp)) +
    br (M (curvature N)) (gravK Lp) = Complex.I • S N Lp := by
  have e : br (H (.const 0) 0 N) (H (.const 0) 0 Lp) = Complex.I • S N Lp := HH _ _ _ _
  rw [H0, H0, expand_comm _ _ _ _ (sub_eq_zero.mpr (M_comm _ _)), gravK_comm, zero_add] at e
  exact e

private theorem Hhalf :
    H (.const 0) (1/2) N = H (.const 0) 0 N + mult (smearedVolume N) := by
  rw [H_decompose, H_base]
  norm_num

/-- Comparing the same bracket with and without the cosmological
multiplier isolates the two kinetic–volume terms. -/
theorem gravK_volume_cross : br (gravK N) (mult (smearedVolume Lp)) +
    br (mult (smearedVolume N)) (gravK Lp) = 0 := by
  have e : br (H (.const 0) (1/2) N) (H (.const 0) (1/2) Lp) =
      br (H (.const 0) 0 N) (H (.const 0) 0 Lp) :=
    (HH _ _ _ _).trans (HH _ _ _ _).symm
  rw [Hhalf, Hhalf, expand_comm _ _ _ _ (br_mult _ _), H_br,
    skew (mult (smearedVolume N)), H_br, ← skew (mult (smearedVolume N))] at e
  exact cancel_left (e.trans (add_zero _).symm)

/-- Twice commuting with total volume gives the lapse-smeared volume. -/
theorem gravK_volume_second :
    br (br (gravK N) (mult metric.v)) (mult metric.v) =
      (3/4:ℂ) • mult (smearedVolume N) := by
  rw [← H_br 0, H_double_volume]

private theorem scale_zero {A : Module.End ℂ Wave} {z : ℂ} (hz : z ≠ 0) (h : z • A = 0) :
    A = 0 := by
  apply LinearMap.ext
  intro p
  have e := LinearMap.congr_fun h p
  rw [LinearMap.smul_apply, LinearMap.zero_apply] at e
  exact (smul_eq_zero.mp e).resolve_left hz

/-- Commuting the vanishing kinetic bracket twice with total volume
leaves twice the commutator of the drift terms. -/
theorem volume_drift_comm :
    br (br (gravK N) (mult metric.v)) (br (gravK Lp) (mult metric.v)) = 0 := by
  let A := gravK N
  let B := gravK Lp
  let V := mult metric.v
  let P := br (br A V) (br B V)
  let C := br A (mult (smearedVolume Lp))
  let E := br (mult (smearedVolume N)) B
  have h : br (br (br A B) V) V = 0 := by
    rw [show br A B = 0 from gravK_comm N Lp, zero_l, zero_l]
  rw [right_jacobi A B V, add_l, right_jacobi (br A V) B V,
    right_jacobi A (br B V) V, gravK_volume_second, gravK_volume_second, scale_l, scale_r] at h
  have z : (3/4:ℂ) • (C + E) = 0 := by
    rw [show C + E = 0 from gravK_volume_cross N Lp, smul_zero]
  change (3/4:ℂ) • E + P + (P + (3/4:ℂ) • C) = 0 at h
  apply scale_zero (by norm_num : (2:ℂ) ≠ 0)
  change (2:ℂ) • P = 0
  rw [two_smul]
  calc
    P + P = (3/4:ℂ) • E + P + (P + (3/4:ℂ) • C) - (3/4:ℂ) • (C + E) := by
      rw [smul_add]
      abel
    _ = 0 := by rw [h, z]; abel

theorem tilted_comm : br (tilted c N) (tilted c Lp) = 0 := by
  have e := right_jacobi (gravK N) (gravK Lp) (mult metric.v)
  rw [gravK_comm, zero_l, add_comm] at e
  rw [tilted, tilted, expand_pair, ← e, volume_drift_comm, gravK_comm,
    smul_zero, smul_zero, zero_add, zero_add]

private theorem drift_curvature :
    br (br (gravK N) (mult metric.v)) (M (curvature Lp)) =
    (-2:ℂ) • M (pairAt N volume (curvature Lp)) := by
  have e := tilted_second 0 N volume (curvature Lp)
  rw [tilted, Complex.ofReal_zero, mul_zero, zero_smul, add_zero, volume, M_label] at e
  exact e

/-- The linear tilt of the kinetic–curvature term vanishes by the
volume's spatial invariance and the polarized ADM cross identity. -/
theorem drift_curvature_cross :
    br (br (gravK N) (mult metric.v)) (M (curvature Lp)) +
    br (M (curvature N)) (br (gravK Lp) (mult metric.v)) = 0 := by
  rw [skew (M (curvature N)), drift_curvature, drift_curvature,
    sym_cross N Lp volume static_volume]
  abel

/-- The field-dependent shift commutes with total volume on the same
domain. This also follows from the just-proved cross cancellation. -/
theorem S_volume_mult : br (S N Lp) (mult metric.v) = 0 := by
  have e := congrArg (fun A => br A (mult metric.v)) (gravK_curvature N Lp)
  have u (f : R) : br (M (curvature f)) (mult metric.v) = 0 := by
    rw [curvature, M_label, br_mult]
  dsimp only at e
  rw [add_l, right_jacobi (gravK N), right_jacobi (M (curvature N)), u, u,
    zero_r, zero_l, add_zero, zero_add, drift_curvature_cross, scale_l] at e
  exact scale_zero Complex.I_ne_zero e.symm

theorem tilted_curvature : br (tilted c N) (M (curvature Lp)) +
    br (M (curvature N)) (tilted c Lp) = Complex.I • S N Lp := by
  rw [tilted, tilted, add_l, add_r, scale_l, scale_r,
    add_add_add_comm, gravK_curvature, ← smul_add, drift_curvature_cross, smul_zero, add_zero]

theorem D_tilted : br (D X) (tilted c N) =
    Complex.I • tilted c (chart.dir X N) := by
  rw [tilted, tilted, add_r, scale_r, left_jacobi, D_gravK, D_volume_mult, zero_r,
    add_zero, scale_l, smul_add, smul_comm (Complex.I * (c:ℂ)) Complex.I]

/-- A complex coefficient records the grading of the gradient term.
No substitution in a formal wave series is made. -/
def deformed (c : ℝ) (x : ℂ) (N : R) : Module.End ℂ Wave :=
  tilted c N + x • M (curvature N)

theorem deformed_DH (c : ℝ) (x : ℂ) (X : Vec R) (N : R) :
    br (D X) (deformed c x N) = Complex.I • deformed c x (chart.dir X N) := by
  rw [deformed, deformed, add_r, scale_r, D_tilted, D_curvature, smul_add,
    smul_comm x Complex.I]

theorem deformed_HH (c : ℝ) (x : ℂ) (N Lp : R) :
    br (deformed c x N) (deformed c x Lp) = (x * Complex.I) • S N Lp := by
  have h : br (M (curvature N)) (M (curvature Lp)) = 0 := sub_eq_zero.mpr (M_comm _ _)
  rw [deformed, deformed, expand_pair, tilted_comm, tilted_curvature, h, smul_zero, smul_zero,
    add_zero, zero_add, smul_smul]

theorem deformed_algebra (c : ℝ) (x : ℂ) (N Lp : R) (X Y : Vec R) :
    br (D X) (D Y) = Complex.I • D (chart.br X Y) ∧
    br (D X) (deformed c x N) = Complex.I • deformed c x (chart.dir X N) ∧
    br (deformed c x N) (deformed c x Lp) = (x * Complex.I) • S N Lp :=
  ⟨DD X Y, deformed_DH c x X N, deformed_HH c x N Lp⟩

/-- The gradient coefficient is detectable on the off-shell domain. -/
theorem deformed_witness (c : ℝ) {x : ℂ} (hx : x ≠ 0) :
    br (deformed c x 1) (deformed c x (sn 0)) ≠ 0 := by
  rw [deformed_HH]
  intro h
  have e := scale_zero (mul_ne_zero hx Complex.I_ne_zero) h
  have he := volume_response_ne (flat 0)
  change (S 1 (sn 0) _).val (flat 0) ≠ 0 at he
  rw [e, LinearMap.zero_apply] at he
  exact he rfl

/-- The two consecutive normal equations suffice for integrability.
No hypothesis involving fixed or field-dependent shifts is used. -/
theorem normal_recursion_shift (c : ℝ) (p : ℕ → Wave)
    (h₀ : ∀ N, tilted c N (p 0) = 0)
    (hs : ∀ N n, tilted c N (p (n+1)) + M (curvature N) (p n) = 0)
    (N Lp : R) (n : ℕ) : S N Lp (p n) = 0 := by
  have step (A : R) (j : ℕ) :
      tilted c A (p (j+1)) = -M (curvature A) (p j) :=
    eq_neg_of_add_eq_zero_left (hs A j)
  have next := LinearMap.congr_fun (tilted_comm N Lp c) (p (n+1))
  rw [br_apply, LinearMap.zero_apply, step, step, map_neg, map_neg,
    sub_eq_zero, neg_inj] at next
  have prev : M (curvature Lp) (tilted c N (p n)) =
      M (curvature N) (tilted c Lp (p n)) := by
    cases n with
    | zero => rw [h₀, h₀, map_zero, map_zero]
    | succ j =>
      rw [step, step, map_neg, map_neg]
      exact congrArg Neg.neg (LinearMap.congr_fun (M_comm (curvature Lp) (curvature N)) (p j))
  have e := LinearMap.congr_fun (tilted_curvature N Lp c) (p n)
  rw [LinearMap.add_apply, LinearMap.smul_apply, br_apply, br_apply, next, prev] at e
  apply (smul_eq_zero.mp _).resolve_left Complex.I_ne_zero
  rw [← e]
  abel

/-- In particular the formal amplitude is annihilated coefficient by
coefficient by each metric-dependent shift furnished by the bracket. -/
theorem S_amplitude (c : ℝ) (hc : c ≠ 0) (N Lp : R) (n : ℕ) :
    S N Lp (amplitude c n) = 0 := by
  refine normal_recursion_shift c _ ?_ (fun A => quantum_recursion c A hc) N Lp n
  intro A
  rw [amplitude_zero]
  exact tilted_seed c A

#print axioms normal_recursion_shift
#print axioms S_amplitude
#print axioms gravK_comm
#print axioms D_gravK
#print axioms D_curvature
#print axioms gravK_curvature
#print axioms gravK_volume_cross
#print axioms gravK_volume_second
#print axioms volume_drift_comm
#print axioms tilted_comm
#print axioms drift_curvature_cross
#print axioms S_volume_mult
#print axioms tilted_curvature
#print axioms D_tilted
#print axioms deformed_DH
#print axioms deformed_HH
#print axioms deformed_algebra
#print axioms deformed_witness
end ADM.Quantum.HJ
