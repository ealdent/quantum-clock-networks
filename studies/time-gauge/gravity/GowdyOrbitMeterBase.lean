import GowdyOrbitPackBase
import GowdySingleAmbient
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Calibrating one paired site of a common-translation preparation

The launch at the selected site has a freely chosen momentum direction.
The physical projection is normalized Haar averaging. Its norm enters
only when passing from the projected vector to a unit input.
-/
noncomputable section
namespace ADM.Gowdy.OrbitMeter
open Weyl Physical Operator Single
open Beam (circumference circumference_pos)
open scoped InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2900
set_option maxRecDepth 3200

def radius (X Y : ℕ → ℝ) (i : ℕ) := Real.sqrt (X i ^ 2 + Y i ^ 2)

def raw (S : Finset ℕ) (X Y : ℕ → ℝ) (r : ℝ) (z : Point) : fixed :=
  evolve z.1 z.2 (OrbitPack.projection S X Y r)

def output (S : Finset ℕ) (X Y : ℕ → ℝ) (r : ℝ) (z : Point) : fixed :=
  evolve z.1 z.2 (OrbitPack.prepared S X Y r)

def calibrated (X Y : ℕ → ℝ) (r : ℝ) (i : ℕ) (a : Pair) (c : ℝ) : Dial fixed :=
  dial i a (c / (r * radius X Y i))

theorem output_unit (S : Finset ℕ) (X Y : ℕ → ℝ) (r : ℝ) (z : Point) :
    ‖output S X Y r z‖ = 1 := by
  rw [output,LinearIsometryEquiv.norm_map,OrbitPack.prepared_unit]

theorem raw_eq (S : Finset ℕ) (X Y : ℕ → ℝ) (r : ℝ) (z : Point) :
    raw S X Y r z = (OrbitPack.weight S X Y r : ℂ) • output S X Y r z := by
  rw [raw,output,←map_smul,OrbitPack.prepared_eq]

theorem projection_eq (S : Finset ℕ) (X Y : ℕ → ℝ) (r : ℝ) :
    OrbitPack.projection S X Y r = P (OrbitPack.input S X Y r) := by
  apply ext_inner_left ℂ
  intro v
  rw [OrbitPack.projection,inner_smul_right,P,
    Submodule.inner_orthogonalProjection_eq_of_mem_left]
  have e : ⟪v,avgMap (OrbitPack.input S X Y r)⟫_ℂ =
      (circumference:ℂ) * ⟪v.val,OrbitPack.input S X Y r⟫_ℂ := inner_projected _ _
  rw [e,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr circumference_pos.ne')]

theorem evolve_project (s t : Time) (x : Sector) :
    evolve s t (P x) = P (evolution s t x) := by
  apply ext_inner_right ℂ
  intro v
  obtain ⟨w,rfl⟩ := (evolve s t).surjective v
  rw [LinearIsometryEquiv.inner_map_map,P,
    Submodule.inner_orthogonalProjection_eq_of_mem_right,
    Submodule.inner_orthogonalProjection_eq_of_mem_right,evolve_val,
    LinearIsometryEquiv.inner_map_map]

theorem dial_project (i : ℕ) (a : Pair) (u : ℝ) (x : Sector) :
    (dial i a u).B (P x) = P ((ambient i a u).B x) := by
  apply ext_inner_right ℂ
  intro v
  rw [(dial i a u).symm,P,
    Submodule.inner_orthogonalProjection_eq_of_mem_right,
    Submodule.inner_orthogonalProjection_eq_of_mem_right,
    (ambient i a u).symm,ambient_fixed]

/-- Compressing the output and the bounded dial cannot increase its residual. -/
theorem compress_error (i : ℕ) (a : Pair) (u b : ℝ) (x : Sector) :
    ‖(dial i a u).B (P x) - b • P x‖ ≤ ‖(ambient i a u).B x - b • x‖ := by
  rw [dial_project,←Complex.coe_smul,←map_smul,←map_sub]
  exact fixed.norm_orthogonalProjection_apply_le _

theorem active {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) (X Y : ℕ → ℝ) (r : ℝ) :
    ∃ δ : ℝ, (OrbitPack.data S X Y r).val i =
      Label.rot δ (axis (r * radius X Y i)) := by
  let w : ℂ := ⟨X i, Y i⟩
  have hw : ‖w‖ = radius X Y i := by
    rw [Complex.norm_def,Complex.normSq_apply]
    simp only [w,radius,sq]
  have hx : radius X Y i * Real.cos w.arg = X i := hw ▸ Complex.norm_mul_cos_arg w
  have hy : radius X Y i * Real.sin w.arg = Y i := hw ▸ Complex.norm_mul_sin_arg w
  refine ⟨-w.arg,?_⟩
  simp only [OrbitPack.data,if_pos hi,OrbitPack.label,axis,Label.rot,
    Real.cos_neg,Real.sin_neg,neg_neg,mul_zero,add_zero]
  congr 1
  · rw [←hx]
    ring
  · rw [←hy]
    ring

#print axioms radius
#print axioms raw
#print axioms output
#print axioms calibrated
#print axioms output_unit
#print axioms raw_eq
#print axioms projection_eq
#print axioms evolve_project
#print axioms dial_project
#print axioms compress_error
#print axioms active

end ADM.Gowdy.OrbitMeter
