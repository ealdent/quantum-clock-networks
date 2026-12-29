import ADMKineticMap

/-!
# Spatial covariance of the kinetic tensor and potential

These identities use a fixed shift X and weight-zero lapse N. The
lapse in the last term is X(N). They are classical identities of the
ADM symbols and their configuration derivatives. Operator ordering
and the domain of any resulting quantum operators are separate issues.
-/
noncomputable section
namespace ADM.Symbol
open Finset
variable {R : Type} [CommRing R] [Algebra ℝ R] {C : Chart R}
variable (g : Metric C) (L : Integral C) (φ : R) (X : Vec R) (N M : R)
variable (p q r : Field R)

theorem lie_sub (B D : Tensor R) :
    lie C X (B-D) = lie C X B - lie C X D := by
  simp only [lie_eq, flow_sub, act_sub, sub_act]
  abel

theorem lie_scale (a : R) (B : Tensor R) :
    lie C X (a • B) = C.dir X a • B + a • lie C X B := by
  have f : flow C X (a • B) = C.dir X a • B + a • flow C X B := by
    ext i j
    simp only [flow, Pi.smul_apply, smul_eq_mul, Electric.Chart.dir_mul, Pi.add_apply]
    ring
  rw [lie_eq, f, act_scale, scale_act, lie_eq, smul_add, smul_add]
  abel

/-- The lowered trace-reversed momentum has weight one.
We retain the contributions from the changing metric and momentum. -/
theorem K_rate (hr : Sym r.1) :
    dK g (lie C X g.q) r.1 + K g (momentumRate C X r.1) =
      lie C X (K g r.1) + C.div X • K g r.1 := by
  let z : State R := ⟨r.1,hr,0,r.2,0,0⟩
  have e := g.lowered_rate z X
  change loweredChange g.q r.1 (lie C X g.q) (momentumRate C X r.1) =
    lie C X (both g.q r.1) + C.div X • both g.q r.1 at e
  have a (H P D : Tensor R) :
      loweredChange g.q P H D = loweredChange g.q P H 0 + both g.q D := by
    simp only [loweredChange, zero_act, zero_add, act_add, both_act]
    abel
  rw [a] at e
  have t : pair (lie C X g.q) r.1 + pair g.q (momentumRate C X r.1) =
      C.dir X (pair g.q r.1) + C.div X * pair g.q r.1 := by
    rw [pair_comm, pair_comm g.q, add_comm, momentum_lie, densityRate, pair_comm]
  have hh : C.dir X (half R) = 0 := dir_const _ _
  simp only [dK, K, lie_sub, lie_scale, Electric.Chart.dir_mul, hh, mul_zero, add_zero]
  ext i j
  have h := congrFun (congrFun e i) j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  linear_combination h - half R * g.q i j * t

/-- This stronger pointwise relation includes the momentum density
rate. It does not yet use integration or move a derivative by parts. -/
theorem kinetic_naturality (hr : Sym r.1) :
    dA g N (v g φ X) r + A g N (rate C X r) + A g (C.dir X N) r =
    dv C X (A g N r) := by
  have hh : C.dir X (half R) = 0 := dir_const _ _
  have h := K_rate g X r hr
  have hw : g.dw (both g.b (lie C X g.q)) = C.dir X g.w - C.div X * g.w :=
    g.invvol_rate X
  apply Prod.ext
  · ext i j
    have y := congrFun (congrFun h i) j
    simp only [dA, A_eq, v, dv, rate, Prod.fst_add, hw, lie_scale, Electric.Chart.dir_mul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at y ⊢
    linear_combination N * g.w * y
  · simp only [dA, A_eq, v, dv, rate, Prod.snd_add, hw, Electric.Chart.dir_mul, hh, densityRate]
    ring

theorem A_test : test L p (A g N r) = test L r (A g N p) := by
  rw [test, A_pair]
  rfl

/-- Kinetic covariance in fully integrated form. The P,ρ slot p may
even be nonsymmetric. Only the transported momentum r requires symmetry. -/
theorem kinetic_covariance (hr : Sym r.1) :
    test L p (dA g N (v g φ X) r) -
      test L p (dv C X (A g N r)) - test L r (dv C X (A g N p)) =
    -test L p (A g (C.dir X N) r) := by
  rw [← kinetic_naturality g φ X N r hr, test_add, test_add, A_test g L N p (rate C X r)]
  linarith [rate_test L X r (A g N p)]

theorem adjoint_covariance (hr : Sym r.1) :
    test L p (dA g N (v g φ X) r) -
      test L (adjoint C X p) (A g N r) - test L (adjoint C X r) (A g N p) =
    -test L p (A g (C.dir X N) r) := by
  rw [← adjoint_test, ← adjoint_test]
  exact kinetic_covariance g L φ X N p r hr

theorem ultralocal_test :
    test L p (dA g M (A g N r) q) = test L p (dA g N (A g M r) q) := by
  rw [ultralocal_map]

/-- Covariance of the multiplication potential, including a local
scalar potential whenever its usual spatial chain rule is satisfied. -/
theorem potential_covariance (z : State R) (Λ : ℝ) (h : LocalPotential C z) :
    g.dPotential z Λ L N (v g z.φ X).1 (v g z.φ X).2 =
      -g.potential z Λ L (C.dir X N) := by
  have y := g.normal_shift z.rest (minimal Λ) X L N h
  have hP : momentumRate C X z.rest.P = 0 := by
    ext i j
    simp [State.rest, momentumRate, up, flow, Electric.Chart.dir, act]
  have hρ : densityRate C X z.rest.ρ = 0 := by
    simp [State.rest, densityRate, Electric.Chart.dir]
  rw [Metric.mixedBracket, hP, hρ] at y
  simp only [v]
  rw [Metric.dPotential_direct _ _ _ _ _ (lie_sym C X g.q g.sq)]
  exact y

theorem massless (z : State R) (Λ : ℝ) (hz : z.V = 0) (hd : z.Vφ = 0) :
    g.dPotential z Λ L N (v g z.φ X).1 (v g z.φ X).2 =
      -g.potential z Λ L (C.dir X N) :=
  potential_covariance g L X N z Λ (by intro i; rw [hz, hd, map_zero, zero_mul])

/-- Pointwise version using B* on the transported momentum. -/
theorem adjoint_map (hr : Sym r.1) :
    dA g N (v g φ X) r - dv C X (A g N r) - A g N (adjoint C X r) =
      -A g (C.dir X N) r := by
  have e : A g N (adjoint C X r) = -A g N (rate C X r) :=
    map_neg (ALinear g N) (rate C X r)
  rw [e, ← kinetic_naturality g φ X N r hr]
  abel

theorem v_sym : Sym (v g φ X).1 := lie_sym C X _ g.sq

theorem dv_sym (hp : Sym p.1) : Sym (dv C X p).1 := lie_sym C X _ hp

theorem dA_test_sym (hh : Sym r.1) :
    test L p (dA g N r q) = test L q (dA g N r p) := by
  rw [test, dA_pair g N r p q hh]
  rfl

/-- The normal-normal kinetic/potential identity in the same paired
variables. The momenta may be varied independently of the fixed state. -/
theorem bridge_test (z : State R) (Λ : ℝ) (hp : Sym p.1) :
    2 * (g.potentialForm z Λ L N (A g M p) - g.potentialForm z Λ L M (A g N p)) =
      test L p (v g z.φ (g.metricShift N M)) :=
  g.bridge { z with P := p.1, sym := hp, ρ := p.2 } Λ L N M

#print axioms adjoint_map
#print axioms bridge_test
#print axioms K_rate
#print axioms kinetic_naturality
#print axioms kinetic_covariance
#print axioms adjoint_covariance
#print axioms ultralocal_test
#print axioms potential_covariance
#print axioms massless
end ADM.Symbol
