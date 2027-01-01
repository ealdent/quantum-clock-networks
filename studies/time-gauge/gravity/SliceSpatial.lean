import SliceSpatialMeter

/-! # Two-sided inverse laws for the actual induced metric on the history space -/
noncomputable section
namespace ADM.Slice.Family
open Filter Set MeasureTheory Pair Shift
open scoped Topology ContDiff Matrix BoundedContinuousFunction
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion.Moving (Segment)
open Quantum (atPoint g)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1300000

variable {s c a T ε : ℝ} {u : Atlas s c} {γ : ℝ → Quantum.TorusAtlas.State}
variable (b : Gauge u) (q : Segment u a T ε γ) (hT : 0 < T) (t : ℝ) (x : X)

private def covariant (i j : Fin 3) : ℝ →ᵇ ℂ :=
  Fiber.symbol (lower b q hT x) (lower_bounds b q hT x) t (some i) (some j)

private def raising (i j : Fin 3) : ℝ →ᵇ ℂ :=
  realSymbol (fun r => (spatialValues b q hT t x r)⁻¹ i j)
    ((spatialValues_inv_cont b q hT t x).matrix_elem i j)
    (spatialValues_inv_bound b q hT t x i j)

private theorem product {A B : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (F G : Fin 3 → Fin 3 → ℝ →ᵇ ℂ)
    (hf : ∀ i j r, F i j r = (A r i j : ℂ)) (hg : ∀ i j r, G i j r = (B r i j : ℂ))
    (hh : ∀ r, A r * B r = 1) (i j : Fin 3) :
    ∑ k, multiplier (F i k) * multiplier (G k j) = if i = j then (1 : Op H) else 0 := by
  have hs : (∑ k, F i k * G k j) = if i = j then (1 : ℝ →ᵇ ℂ) else 0 := by
    apply BoundedContinuousFunction.ext
    intro r
    rw [BoundedContinuousFunction.sum_apply]
    simp only [BoundedContinuousFunction.mul_apply,hf,hg,← Complex.ofReal_mul,
      ← Complex.ofReal_sum,← Matrix.mul_apply,hh,Matrix.one_apply]
    split <;> simp
  simp only [← map_mul,← map_sum,hs]
  split <;> simp

theorem spatial_mul_raisedSpatial :
    spatial b q hT t x * raisedSpatial b q hT t x = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply,Matrix.one_apply]
  exact product (A := spatialValues b q hT t x) (B := fun r => (spatialValues b q hT t x r)⁻¹)
    (covariant b q hT t x) (raising b q hT t x) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun r => Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      (spatialValues_pos b q hT t x r).det_pos.ne')) i j

theorem raisedSpatial_mul_spatial :
    raisedSpatial b q hT t x * spatial b q hT t x = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply,Matrix.one_apply]
  exact product (B := spatialValues b q hT t x) (A := fun r => (spatialValues b q hT t x r)⁻¹)
    (raising b q hT t x) (covariant b q hT t x) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun r => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
      (spatialValues_pos b q hT t x r).det_pos.ne')) i j

private theorem adjoint_entry {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (F : Fin 3 → Fin 3 → ℝ →ᵇ ℂ) (hf : ∀ i j r, F i j r = (A r i j : ℂ))
    (hp : ∀ r, (A r).PosDef) (i j : Fin 3) :
    ContinuousLinearMap.adjoint (multiplier (F i j)) = multiplier (F j i) := by
  rw [multiplier_adjoint]
  apply congrArg multiplier
  apply BoundedContinuousFunction.ext
  intro r
  have he : A r i j = A r j i := by simpa only [star_trivial] using (hp r).isHermitian.apply j i
  rw [BoundedContinuousFunction.star_apply,hf,hf,Complex.star_def,Complex.conj_ofReal,he]

theorem spatial_adjoint (i j : Fin 3) :
    ContinuousLinearMap.adjoint (spatial b q hT t x i j) = spatial b q hT t x j i :=
  adjoint_entry (A := spatialValues b q hT t x) (covariant b q hT t x)
    (fun _ _ _ => rfl) (spatialValues_pos b q hT t x) i j

theorem raisedSpatial_adjoint (i j : Fin 3) :
    ContinuousLinearMap.adjoint (raisedSpatial b q hT t x i j) = raisedSpatial b q hT t x j i :=
  adjoint_entry (A := fun r => (spatialValues b q hT t x r)⁻¹) (raising b q hT t x)
    (fun _ _ _ => rfl) (fun r => (spatialValues_pos b q hT t x r).inv) i j

theorem spatial_hermitian : (spatial b q hT t x).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => spatial_adjoint b q hT t x j i

theorem raisedSpatial_hermitian : (raisedSpatial b q hT t x).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => raisedSpatial_adjoint b q hT t x j i

/-- This is the same raising map as in the common frame's deformation law. -/
theorem spatialValues_up (r : ℝ) (l : Cov) :
    (commonFrame b q hT (parameter hT r)).up (jet (horizontal t) x) l =
      (spatialValues b q hT t x r)⁻¹ *ᵥ Einstein.components l :=
  spatialAt_up b q hT t x (index T r) l

theorem raisedSpatial_up_ae (i j : Fin 3) (ψ : H) :
    ⇑(raisedSpatial b q hT t x i j ψ) =ᵐ[volume] fun r =>
      (((commonFrame b q hT (parameter hT r)).up (jet (horizontal t) x)
        (ContinuousLinearMap.proj j : Cov) i : ℝ) : ℂ) * ψ r := by
  have hj : Einstein.components (ContinuousLinearMap.proj j) = Pi.single j 1 := by
    funext k
    simp [Einstein.components,Pi.single_apply,eq_comm]
  filter_upwards [raisedSpatial_ae b q hT t x i j ψ] with r hr
  rw [hr,spatialValues_up,hj,Matrix.mulVec_single_one]
  rfl

#print axioms raisedSpatial_up_ae
#print axioms spatial_hermitian
#print axioms raisedSpatial_hermitian
#print axioms spatial_mul_raisedSpatial
#print axioms raisedSpatial_mul_spatial
#print axioms spatial_adjoint
#print axioms raisedSpatial_adjoint
end ADM.Slice.Family
