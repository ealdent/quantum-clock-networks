import SliceSpatialBase

/-! # Bounded spatial metric and raising operators from the compact frame parameter -/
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

/-- The actual induced metric at a point along the history variable. -/
def spatialValues (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  spatialAt b q hT t x (index T r)

theorem spatialValues_eq {t : ℝ} (ht : |t| ≤ T/2) (x : X) (r : ℝ) :
    spatialValues b q hT t x r = atPoint (u.q (γ (cut T (r+t)))) x := by
  rw [spatialValues,spatialAt_eq,cut_index hT ht,add_comm t r]

theorem spatialValues_inv {t : ℝ} (ht : |t| ≤ T/2) (x : X) (r : ℝ) :
    (spatialValues b q hT t x r)⁻¹ = atPoint (g (u.z (γ (cut T (r+t))))).b x := by
  rw [spatialValues,spatialAt_inv,cut_index hT ht,add_comm t r]

theorem spatialValues_pos (r : ℝ) : (spatialValues b q hT t x r).PosDef :=
  spatialAt_pos b q hT t x _

theorem spatialValues_inv_cont :
    Continuous (fun r => (spatialValues b q hT t x r)⁻¹) :=
  (spatialAt_inv_cont b q hT t x).comp (index_continuous T)

theorem spatialValues_inv_bound (i j : Fin 3) :
    ∃ C : ℝ, ∀ r, |(spatialValues b q hT t x r)⁻¹ i j| ≤ C := by
  obtain ⟨C,hC⟩ := (band_compact T).exists_bound_of_continuousOn
    ((spatialAt_inv_cont b q hT t x).matrix_elem i j).continuousOn
  refine ⟨C,?_⟩
  intro r
  simpa only [Real.norm_eq_abs] using hC (index T r) (index_mem hT r)

/-- Spatial restriction of the covariant spacetime operator. -/
def spatial : Matrix (Fin 3) (Fin 3) (Op H) :=
  Matrix.of fun i j => tensor b q hT t x (some i) (some j)

/-- Invert the induced three-metric at each parameter, then multiply. -/
def raisedSpatial : Matrix (Fin 3) (Fin 3) (Op H) :=
  Matrix.of fun i j => meter (fun r => (spatialValues b q hT t x r)⁻¹ i j)
    ((spatialValues_inv_cont b q hT t x).matrix_elem i j)
    (spatialValues_inv_bound b q hT t x i j)

theorem spatial_apply (i j : Fin 3) :
    spatial b q hT t x i j = tensor b q hT t x (some i) (some j) := rfl

theorem spatial_ae (i j : Fin 3) (ψ : H) :
    ⇑(spatial b q hT t x i j ψ) =ᵐ[volume]
      fun r => (spatialValues b q hT t x r i j : ℂ) * ψ r :=
  meter_ae (fun r => lower b q hT x t r (some i) (some j))
    ((lower_bounds b q hT x).cont t (some i) (some j))
    ((lower_bounds b q hT x).bound t (some i) (some j)) ψ

theorem raisedSpatial_ae (i j : Fin 3) (ψ : H) :
    ⇑(raisedSpatial b q hT t x i j ψ) =ᵐ[volume]
      fun r => ((spatialValues b q hT t x r)⁻¹ i j : ℂ) * ψ r :=
  meter_ae _ ((spatialValues_inv_cont b q hT t x).matrix_elem i j)
    (spatialValues_inv_bound b q hT t x i j) ψ

theorem spatial_positive (r : ℝ) (v : X) (hv : v ≠ 0) :
    0 < v ⬝ᵥ (spatialValues b q hT t x r *ᵥ v) := by
  simpa only [star_trivial] using (spatialValues_pos b q hT t x r).2 v hv

theorem spatial_representation :
    ∃ A : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j ψ, ⇑(spatial b q hT t x i j ψ) =ᵐ[volume] fun r => (A r i j : ℂ) * ψ r) ∧
      (∀ r, ∀ v : X, v ≠ 0 → 0 < v ⬝ᵥ (A r *ᵥ v)) ∧
      (∀ i j ψ, ⇑(raisedSpatial b q hT t x i j ψ) =ᵐ[volume]
        fun r => ((A r)⁻¹ i j : ℂ) * ψ r) :=
  ⟨_,spatial_ae b q hT t x,spatial_positive b q hT t x,raisedSpatial_ae b q hT t x⟩

#print axioms spatialValues_inv
#print axioms spatialValues_inv_bound
#print axioms spatial_representation
end ADM.Slice.Family
