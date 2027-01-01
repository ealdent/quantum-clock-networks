import ADMQuantumAlgebra
import ADMVolumeSpatial
import ADMVolumeSymbol

/-!
# Metric scaling detects the structure function

The dilation rescales the metric and leaves the scalar unchanged.
A fixed shift commutes with it. The shift of the normal-normal bracket
contains the inverse metric and has a different commutator. All
derivatives use the admissible variation curves of the local calculus.
-/

noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

/-- Infinitesimal dilation in the same convention as the spatial generator. -/
def E : Module.End ℂ Wave := Calculus.D metricDilation

theorem dilation_dX (z : Q) (v : Fields J) :
    metricDilation.dX z v = pack ((unpack (project region.flip v)).1, 0) := by
  funext k
  rcases k with _ | ⟨i,j⟩
  · change region.velocity z 0 v = 0
    apply region.unique
    simp only [map_zero]
    exact JetVariation.const _
  · exact velocity_q z v i j

theorem dilation_q (z : Q) (i j : I) :
    region.velocity z (metric.q i j) (metricDilation.X z) = (g z).q i j := by
  rw [velocity_q, dilation_X, project_pack ((g z).q, 0) (g z).sq, unpack_pack]

theorem dilation_scalar (z : Q) :
    region.velocity z scalar (metricDilation.X z) = 0 := by
  rw [velocity_scalar, dilation_X, project_pack ((g z).q, 0) (g z).sq, unpack_pack]

/-- Differentiate the inverse identity for the actual local metric. -/
theorem dilation_b (z : Q) (i j : I) :
    region.velocity z (metric.b i j) (metricDilation.X z) = -(g z).b i j := by
  have hq : (region.prolong z (metricDilation.X z)).tensor metric.q =
      jetT (g z).q (both (g z).q (g z).b) := by
    rw [(g z).lower_inverse]
    funext a b
    exact Prod.ext (read_q z a b) (dilation_q z a b)
  have hb := (region.prolong z (metricDilation.X z)).inverse_j metric (g z) hq (read_b z)
  exact congrArg Prod.snd (congrFun (congrFun hb i) j)

private theorem wedge_const (N M : R) (i : I) :
    Metric.wedge region.space (region.constant N) (region.constant M) i =
      region.constant (Metric.wedge chart N M i) := by
  apply region.extForm
  intro z
  simp only [Metric.wedge, grad, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub,
    map_mul, Region.read_space, Region.read_const]

private theorem neg_sum_product {A : Type} [CommRing A] (f h : I → A) :
    (∑ i, -f i * h i) = -∑ i, f i * h i := by
  simp only [neg_mul, Finset.sum_neg_distrib]

theorem dilation_metricShift (N M : R) (z : Q) (i : I) :
    region.velocity z (metric.metricShift (region.constant N) (region.constant M) i)
      (metricDilation.X z) = -(g z).metricShift N M i := by
  simp only [Metric.metricShift, applyVec, wedge_const, velocity_sum, Region.velocity_mul,
    Region.velocity_const, Region.read_const, dilation_b, mul_zero, add_zero]
  exact neg_sum_product ((g z).b i) (Metric.wedge chart N M)

/-- The change of the inverse metric cancels the explicit metric in
the Lie derivative. The scalar retains the variation of the shift. -/
theorem deform_dilation (N M : R) (z : Q) :
    (deform N M).dX z (metricDilation.X z) =
      pack (0, -chart.dir ((g z).metricShift N M) (phi z)) := by
  let Y := metric.metricShift (region.constant N) (region.constant M)
  funext k
  rcases k with _ | ⟨i,j⟩
  · change region.velocity z (region.space.dir Y scalar) (metricDilation.X z) =
      -chart.dir ((g z).metricShift N M) (phi z)
    simp only [Y, Electric.Chart.dir, velocity_sum, Region.velocity_mul, dilation_metricShift,
      Region.read_space, read_scalar, Region.velocity_space, dilation_scalar, map_zero,
      mul_zero, add_zero]
    exact neg_sum_product ((g z).metricShift N M) (fun i => chart.d i (phi z))
  · change region.velocity z (lie region.space Y metric.q i j) (metricDilation.X z) = 0
    rw [lie, velocity_sum]
    apply Finset.sum_eq_zero
    intro a _
    simp only [Y, Region.velocity_add, Region.velocity_mul, dilation_metricShift,
      Region.read_space, read_q, Region.velocity_space, dilation_q, read_metricShift,
      map_neg]
    ring

theorem dilation_deform_bracket (N M : R) (z : Q) :
    metricDilation.dX z ((deform N M).X z) - (deform N M).dX z (metricDilation.X z) =
      (deform N M).X z := by
  rw [dilation_dX, deform_dilation, deform_X, project_pack _ (Symbol.v_sym _ _ _), unpack_pack]
  funext k
  rcases k with _ | ⟨i,j⟩ <;> simp [pack, Symbol.v]

theorem dilation_tangent_bracket (X : Vec R) (z : Q) :
    metricDilation.dX z ((tangent X).X z) - (tangent X).dX z (metricDilation.X z) = 0 := by
  rw [dilation_dX, tangent_X, project_pack _ (Symbol.v_sym _ _ _), unpack_pack,
    tangent_dX, dilation_X, project_pack ((g z).q, 0) (g z).sq, unpack_pack, sub_eq_zero]
  simp only [Symbol.v, Symbol.dv, Electric.Chart.dir, map_zero, mul_zero, Finset.sum_const_zero]

theorem ES (N M : R) : E * S N M - S N M * E = Complex.I • S N M :=
  Calculus.DD metricDilation (deform N M) (deform N M) (dilation_deform_bracket N M)

theorem ED (X : Vec R) : E * D X - D X * E = 0 := by
  have hz (z : Q) : (tangent 0).X z = 0 := by
    rw [tangent_X]
    funext k
    rcases k with _ | ⟨i,j⟩ <;> simp [Symbol.v, Electric.Chart.dir, lie, pack]
  have h := Calculus.DD metricDilation (tangent X) (tangent 0)
    (fun z => (dilation_tangent_bracket X z).trans (hz z).symm)
  have e := Calculus.DD metricDilation metricDilation (tangent 0)
    (fun z => (sub_self _).trans (hz z).symm)
  exact h.trans (e.symm.trans (sub_self (E * E)))

#print axioms dilation_b
#print axioms dilation_metricShift
#print axioms deform_dilation
#print axioms dilation_deform_bracket
#print axioms dilation_tangent_bracket
#print axioms ES
#print axioms ED
end ADM.Quantum
