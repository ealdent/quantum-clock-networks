import ADMVelocity

/-!
# The shift generator and the gravitational trace residual

The shift is defined by the canonical momenta paired with ordinary
Lie derivatives. Its divergence form will be a consequence of metric
compatibility, symmetry, and one integration by parts.
-/
noncomputable section
namespace ADM
open Finset
variable {R : Type} [CommRing R] [Algebra ℝ R] {C : Chart R}

/-- Lie derivative of a covariant two-tensor, in coordinates. -/
def lie (C : Chart R) (U : Vec R) (q : Tensor R) : Tensor R := fun i j =>
  ∑ k, (U k * C.d k (q i j) + q k j * C.d i (U k) + q i k * C.d j (U k))

def lowerConn (G : Connection R) (X : Vec R) : Tensor R :=
  fun i j => ∑ k, G k i j * X k

omit [Algebra ℝ R] in
theorem contract_conn (P : Tensor R) (G : Connection R) (X : Vec R) :
    pair P (lowerConn G X) = dot X (top G P) := by
  simp only [pair, lowerConn, top, dot, mul_sum]
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem total_derivative (L : Integral C) (X : Vec R) : L.avg (C.div X) = 0 := by
  simp [Electric.Chart.div, L.stokes]

namespace Metric
variable (g : Metric C) (z : State R) (p : Coupling)

/-- The Christoffel formula follows from the geometric data. -/
theorem christoffel (i j k : I) :
    2 * (∑ l, g.G l i j * g.q l k) =
      C.d i (g.q j k) + C.d j (g.q i k) - C.d k (g.q i j) := by
  simp only [g.metric, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro l _
  rw [g.torsion l j i, g.torsion l k i, g.torsion l k j, g.sq j l]
  ring

theorem coordinate_lie (U : Vec R) :
    let X := applyVec g.q U
    lie C U g.q = jac C X + transpose (jac C X) - (2 : R) • lowerConn g.G X := by
  ext i j
  have c : 2 * lowerConn g.G (applyVec g.q U) i j =
      ∑ k, (C.d i (g.q j k) + C.d j (g.q i k) - C.d k (g.q i j)) * U k := by
    simp only [lowerConn, applyVec, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [← g.christoffel, mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, transpose, c]
  simp only [jac, applyVec, lie, map_sum, Derivation.leibniz, smul_eq_mul,
    ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [g.sq k j]
  ring

def D (L : Integral C) (U : Vec R) : ℝ :=
  L.avg (pair z.P (lie C U g.q) + z.ρ * C.dir U z.φ)

theorem momentum_local (U : Vec R) :
    pair z.P (lie C U g.q) =
      2 * C.div (applyVec z.P (applyVec g.q U)) - 2 * dot (applyVec g.q U) (g.divP z.P) := by
  rw [coordinate_lie, pair_sub, pair_add, pair_transpose, sym_transpose z.sym, pair_mul,
    contract_conn, div_apply, divP, dot_add, dot_comm (divT _ _)]
  ring

theorem shift (L : Integral C) (X : Vec R) :
    g.D z L (applyVec g.b X) = L.avg
      (-2 * dot X (g.divP z.P) + z.ρ * dot X (applyVec g.b (grad C z.φ))) := by
  have e : applyVec g.q (applyVec g.b X) = X := funext (sum_hit _ _ g.reverse X)
  have f : C.dir (applyVec g.b X) z.φ = dot X (applyVec g.b (grad C z.φ)) := by
    change dot (applyVec g.b X) (grad C z.φ) = _
    rw [dot_comm, dot_sym g.sb]
  rw [D, momentum_local, e, f, two_mul, map_add, map_sub, map_add, total_derivative,
    map_add, neg_mul, map_neg]
  abel

theorem divP_sub (A B : Tensor R) :
    g.divP (A - B) = g.divP A - g.divP B := by
  ext i
  simp only [divP, divT, map_sub, top, Pi.add_apply, Pi.sub_apply, sum_sub_distrib]
  rw [pair_comm (A-B), pair_sub, pair_comm (g.G i), pair_comm (g.G i)]
  abel

theorem divP_const (A : Tensor R) (x : ℝ) :
    g.divP (constR R x • A) = constR R x • g.divP A := by
  ext i
  simp only [divP, divT, top_scale, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz,
    d_const, mul_zero, add_zero, mul_add, mul_sum]

theorem grad_div (f : R) :
    g.divP ((g.v * f) • g.b) = g.v • applyVec g.b (grad C f) := by
  rw [mul_smul, div_weight, div_cov_scale _ g.sb]
  have e : g.divCov g.b = 0 := by ext i; simp [divCov, cov_inverse]
  rw [e, smul_zero, zero_add]

/-- Gravitational current as a trace-subtracted momentum divergence. -/
theorem current_divP {T : Tensor R} (ht : Sym T) :
    g.current (g.change T) =
      g.divP (g.v • (T - pair g.q T • g.b)) := by
  rw [current_change _ ht, smul_sub, smul_sub, ← mul_smul, divP_sub, div_weight, grad_div]

/-- The trace of the momentum density is a density. Its covariant
gradient is v ∂(τ/v), so a spatial constant mean curvature makes it vanish. -/
def traceGradient : Vec R := g.v • applyVec g.b (grad C (g.w * g.tau z))

theorem trace_div : g.divP (g.tau z • g.b) = g.traceGradient z := by
  unfold traceGradient
  rw [← grad_div, ← mul_assoc, g.volume, one_mul]

theorem trace_reverse :
    let T := g.velocity z p
    g.v • (T - pair g.q T • g.b) =
      constR R 2 • z.P - constR R (2 * (1 - 2 * p.lam)) • (g.tau z • g.b) := by
  simp only [velocity, pair_mul, pair_sub, g.trace_dim, constR, map_mul, map_sub, map_ofNat,
    map_one, tau]
  ext i j
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  linear_combination (2 * (z.P i j - (1 - 2 * algebraMap ℝ R p.lam) *
    pair g.q z.P * g.b i j)) * g.volume

theorem gravity_current :
    g.current (g.change (g.velocity z p)) =
      constR R 2 • g.divP z.P - constR R (2 * (1 - 2 * p.lam)) • g.traceGradient z := by
  rw [current_divP _ (g.velocity_sym z p), trace_reverse, divP_sub,
    divP_const, divP_const, trace_div]

end Metric
#print axioms Metric.christoffel
#print axioms Metric.coordinate_lie
#print axioms Metric.shift
#print axioms Metric.trace_reverse
#print axioms Metric.gravity_current
end ADM
