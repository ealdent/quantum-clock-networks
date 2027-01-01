import ADMScale

/-! # Integrated metric dilation weights for the massless ADM constraint

The dilation rescales the covariant metric with the scalar held fixed.
In the kinetic contraction the two momentum arguments themselves
transform. Including both changes gives the same weight for the metric
and scalar kinetic terms. In the potential, the cosmological term is
separated from the curvature and scalar gradient.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 850000

section Spatial
variable {A : Type} [CommRing A] [Algebra ℝ A] {C : Chart A} (m : Metric C)
  (N : A) (p r : Symbol.Field A)

private theorem dilated_K (P : Tensor A) :
    Symbol.dK m m.q P = Symbol.K m P + Symbol.K m P := by
  simp only [Symbol.dK, Symbol.K, loweredChange, zero_act, zero_add, both_act]
  abel

private theorem symm_K (P Q : Tensor A) : pair P (Symbol.K m Q) = pair Q (Symbol.K m P) := by
  simp only [Symbol.K, pair_sub, pair_mul, pair_both m.q P Q m.sq,
    pair_comm m.q P, pair_comm m.q Q]
  ring

/-- Both metric slots in the inverse DeWitt tensor carry weight one.
The tangent of the dilation acts as the identity on the metric component
and as zero on the scalar component. -/
theorem symbol_weight :
    Symbol.contract p (Symbol.dA m N (m.q,0) r) -
      Symbol.contract p ((Symbol.A m N r).1,0) -
      Symbol.contract r ((Symbol.A m N p).1,0) =
    constR A (-3/2) * Symbol.contract p (Symbol.A m N r) := by
  have c : constR A (-3/2) = -(3 * half A) := by
    rw [show (-3/2:ℝ) = -(3*(1/2)) by norm_num]
    simp only [constR, half, map_neg, map_mul, map_ofNat]
  simp only [Symbol.contract, Symbol.dA, Symbol.dw_eq, pair_comm m.b m.q,
    m.trace_dim, dilated_K, Symbol.A_eq, pair_add, pair_mul, mul_zero, add_zero,
    symm_K m r.1 p.1, c]
  ring

private theorem test_weight (l : Integral C) :
    Symbol.test l p (Symbol.dA m N (m.q,0) r) -
      Symbol.test l p ((Symbol.A m N r).1,0) -
      Symbol.test l r ((Symbol.A m N p).1,0) =
    (-3/2:ℝ) * Symbol.test l p (Symbol.A m N r) := by
  rw [Symbol.test, Symbol.test, Symbol.test, Symbol.test,
    ← map_sub, ← map_sub, symbol_weight, average_const]

private theorem potential_local_weight (s : State A) (h : s.V = 0) :
    m.potentialLocal s 0 m.b 0 = half A * m.energy s.rest (minimal 0) := by
  simp only [Metric.potentialLocal, Metric.dv, m.trace_dim, Metric.energy, Metric.kinetic,
    Metric.tau, Metric.ric, Metric.normGrad, State.rest, minimal, h, zero_pair, pair_zero,
    constR, map_zero, map_one]
  linear_combination (-m.v * pair m.b (ricci C m.G) +
    half A * m.v * pair m.b (outer (grad C s.φ) (grad C s.φ))) * (two_half (R := A))

/-- The derivative of the smearing contributes no residual for the
uniform metric dilation. The raised variation is the parallel inverse
metric and its trace is spatially constant. -/
theorem potential_weight (s : State A) (h : s.V = 0) (l : Integral C) :
    m.dPotential s 0 l N m.q 0 = (1/2:ℝ) * m.potential s 0 l N := by
  have b : both m.b m.q = m.b := by
    rw [both_act, sym_transpose m.sb, ← act_assoc, m.inverse, delta_act]
  have div : m.divCov m.b = 0 := by ext i; simp [Metric.divCov, m.cov_inverse]
  have tr : grad C (pair m.q m.b) = 0 := by
    funext i
    change C.d i (pair m.q m.b) = 0
    rw [← m.contract_cov, m.cov_inverse, pair_zero]
  have zg : grad C 0 = 0 := funext fun _ => map_zero _
  have za : applyVec m.b 0 = 0 := by ext i; simp [applyVec]
  have zd (x : Vec A) : dot 0 x = 0 := by simp [dot]
  have dz (x : Vec A) : dot x 0 = 0 := by rw [dot_comm, zd]
  simp only [Metric.dPotential, b, div, tr, zg, za, sub_self, smul_zero, zd, dz, mul_zero,
    add_zero, potential_local_weight m s h, Metric.potential, Metric.H]
  rw [← average_const, mul_left_comm N]
  rfl

end Spatial

variable (z : Q) (N : R) (a b : L)

private theorem kernel_weight :
    pairing (region.mom z a) ((kernel N).dA z (metricDilation.X z) (region.mom z b)) -
      pairing (region.mom z a) (metricDilation.dX z ((kernel N).A z (region.mom z b))) -
      pairing (region.mom z b) (metricDilation.dX z ((kernel N).A z (region.mom z a))) =
    (-3/2:ℝ) * pairing (region.mom z a) ((kernel N).A z (region.mom z b)) := by
  simp only [kernel_dA, kernel_A, dilation_dX, dilation_X,
    project_pack ((g z).q,0) (g z).sq,
    project_pack _ (Symbol.A_sym _ _ _ (momentum_symmetric z a)),
    project_pack _ (Symbol.A_sym _ _ _ (momentum_symmetric z b)),
    pairing_unpack, unpack_pack]
  exact test_weight (g z) N _ _ integral

theorem dilation_volume :
    region.calculus.value z (metricDilation.S metric.v) =
      (3/2:ℝ) * region.calculus.value z metric.v := metric_dilation_rate z

theorem dilation_potential :
    region.calculus.value z (metricDilation.S (normal (Interaction.const 0) 0 N).U) =
      (1/2:ℝ) * region.calculus.value z (normal (Interaction.const 0) 0 N).U := by
  rw [metricDilation.value, dilation_X, value_potential]
  change pairing (region.mom z (potentialDensity (Interaction.const 0) 0 N)) (pack ((g z).q,0)) = _
  rw [derivative_potential, project_pack ((g z).q,0) (g z).sq, unpack_pack]
  exact potential_weight (g z) N _ (by simp [Interaction.const, Interaction.state, constR]) integral

theorem dilation_gamma :
    region.calculus.value z (metricDilation.S ((normal (Interaction.const 0) 0 N).N a b)) =
      (-3/2:ℝ) * region.calculus.value z ((normal (Interaction.const 0) 0 N).N a b) +
      region.calculus.value z ((normal (Interaction.const 0) 0 N).N (metricDilation.S a) b) +
      region.calculus.value z ((normal (Interaction.const 0) 0 N).N a (metricDilation.S b)) := by
  let n := normal (Interaction.const 0) 0 N
  change region.calculus.value z (metricDilation.S (n.N a b)) =
    (-3/2:ℝ) * region.calculus.value z (n.N a b) +
    region.calculus.value z (n.N (metricDilation.S a) b) +
    region.calculus.value z (n.N a (metricDilation.S b))
  rw [metricDilation.value, n.diff, (n.sym z).on_atom, (n.sym z).on_atom, (n.sym z).on_atom,
    (n.sym z).symm (region.calculus.momentum z a) (region.calculus.momentum z (metricDilation.S b)),
    metricDilation.diff, metricDilation.diff,
    region.calculus.symm z a (metricDilation.X z), region.calculus.symm z b (metricDilation.X z)]
  have e : n.dA z (metricDilation.X z) (region.calculus.momentum z a)
      (region.calculus.momentum z b) -
    region.calculus.pair (region.calculus.momentum z a)
      (metricDilation.dX z (n.A z (region.calculus.momentum z b))) -
    region.calculus.pair (region.calculus.momentum z b)
      (metricDilation.dX z (n.A z (region.calculus.momentum z a))) =
    (-3/2:ℝ) * region.calculus.pair (region.calculus.momentum z a)
      (n.A z (region.calculus.momentum z b)) := kernel_weight z N a b
  linear_combination e

#print axioms symbol_weight
#print axioms potential_weight
#print axioms dilation_volume
#print axioms dilation_potential
#print axioms dilation_gamma
end ADM.Quantum.HJ
