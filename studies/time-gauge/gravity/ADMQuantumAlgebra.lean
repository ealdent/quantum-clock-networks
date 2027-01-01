import ADMPotential
import ADMTransportMap
import MetricCommutators

/-! # Quantum hypersurface deformations for a metric and interacting scalar

The equalities below are identities of complex-linear endomorphisms
of a common space of functions on smooth configurations. The kinetic
term uses the mixed Hessian of products of local integrals. No normal
or tangential constraint is imposed on the test functions.
-/
noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

abbrev Wave := Domain.Wave region.calculus.value

/-- The Einstein-scalar generator under the mixed Hessian prescription. -/
def H (u : Interaction) (Λ : ℝ) (N : R) : Module.End ℂ Wave :=
  Calculus.H region.locality (normal u Λ N)

/-- A spatial deformation by a prescribed vector field. -/
def D (X : Vec R) : Module.End ℂ Wave := Calculus.D (tangent X)

/-- The spatial deformation with the inverse metric inside the vector field. -/
def S (N M : R) : Module.End ℂ Wave := Calculus.D (deform N M)

variable (u : Interaction) (Λ : ℝ) (N M : R) (X Y : Vec R) (z : Q)
variable (a b c : L)

theorem highest_order :
    (normal u Λ N).dA z ((normal u Λ M).A z (region.mom z a))
        (region.mom z b) (region.mom z c) =
    (normal u Λ M).dA z ((normal u Λ N).A z (region.mom z a))
        (region.mom z b) (region.mom z c) := by
  have hs := momentum_symmetric z a
  simp only [normal, Region.normal, kernel_A, kernel_dA, pairing_unpack,
    project_pack _ (Symbol.A_sym _ _ _ hs), unpack_pack]
  exact Symbol.ultralocal_test (g z) integral M N _ _ _

/-- Antisymmetrising the two multiplication terms against the kinetic
terms generates the spatial action on every local observable. -/
theorem cross :
    2 * (pairing (region.mom z (potentialDensity u Λ N)) ((kernel M).A z (region.mom z a)) -
      pairing (region.mom z (potentialDensity u Λ M)) ((kernel N).A z (region.mom z a))) =
      pairing (region.mom z a) ((deform N M).X z) := by
  have hs := momentum_symmetric z a
  rw [kernel_A, kernel_A, derivative_test _ _ _ _ _ (Symbol.A_sym _ _ _ hs),
    derivative_test _ _ _ _ _ (Symbol.A_sym _ _ _ hs), deform_X,
    pairing_unpack, unpack_pack]
  exact Symbol.bridge_test (g z) integral N M _ (u.state z) Λ hs

theorem HH : H u Λ N * H u Λ M - H u Λ M * H u Λ N = Complex.I • S N M :=
  Calculus.HH region.locality (normal u Λ N) (normal u Λ M) (deform N M)
    (highest_order u Λ N M) (cross u Λ N M)

theorem kinetic_transport :
    (normal u Λ N).dA z ((tangent X).X z) (region.mom z a) (region.mom z b) -
      pairing (region.mom z a) ((tangent X).dX z ((kernel N).A z (region.mom z b))) -
      pairing (region.mom z b) ((tangent X).dX z ((kernel N).A z (region.mom z a))) =
      -pairing (region.mom z a) ((kernel (chart.dir X N)).A z (region.mom z b)) := by
  have ha := momentum_symmetric z a
  have hb := momentum_symmetric z b
  simp only [normal, Region.normal, tangent_X, tangent_dX, kernel_A, kernel_dA,
    project_pack _ (Symbol.v_sym _ _ _), project_pack _ (Symbol.A_sym _ _ _ ha),
    project_pack _ (Symbol.A_sym _ _ _ hb), pairing_unpack, unpack_pack]
  exact Symbol.kinetic_covariance (g z) integral (phi z) X N _ _ hb

private theorem transport_pair {T : Type} [CommRing T] [Algebra ℝ T] {C : Chart T}
    (G : Metric C) (l : Integral C) (x : Vec T) (n : T) (s : State T) (b : ℝ)
    (h : LocalPotential C s) :
    G.potentialForm s b l n (Symbol.v G s.φ x) = -G.potential s b l (C.dir x n) :=
  Symbol.potential_covariance G l x n s b h

theorem potential_transport :
    pairing (region.mom z (potentialDensity u Λ N)) ((tangent X).X z) =
      -region.calculus.value z (normal u Λ (chart.dir X N)).U := by
  rw [tangent_X, derivative_test _ _ _ _ _ (Symbol.v_sym _ _ _), value_potential]
  exact transport_pair (g z) integral X N (u.state z) Λ (u.local_potential z)

theorem DH : D X * H u Λ N - H u Λ N * D X = Complex.I • H u Λ (chart.dir X N) :=
  Calculus.DH region.locality (tangent X) (normal u Λ N) (normal u Λ (chart.dir X N))
    (kinetic_transport u Λ N X) (potential_transport u Λ N X)

theorem DD : D X * D Y - D Y * D X = Complex.I • D (chart.br X Y) := by
  refine Calculus.DD (tangent X) (tangent Y) (tangent (chart.br X Y)) ?_
  intro q
  simp only [tangent_X, tangent_dX, project_pack _ (Symbol.v_sym _ _ _), unpack_pack]
  simpa only [map_sub, packLinear_apply] using
    congrArg packLinear (Symbol.shift_commutator (g q) (phi q) X Y)

/-- The three brackets, with arbitrary lapse and shift and no restriction
on the cosmological constant or the permitted scalar interaction. -/
theorem hypersurface_deformations :
    (D X * D Y - D Y * D X = Complex.I • D (chart.br X Y)) ∧
    (D X * H u Λ N - H u Λ N * D X = Complex.I • H u Λ (chart.dir X N)) ∧
    (H u Λ N * H u Λ M - H u Λ M * H u Λ N = Complex.I • S N M) :=
  ⟨DD X Y, DH u Λ N X, HH u Λ N M⟩

#print axioms highest_order
#print axioms cross
#print axioms HH
#print axioms kinetic_transport
#print axioms potential_transport
#print axioms DH
#print axioms DD
#print axioms hypersurface_deformations

end ADM.Quantum
