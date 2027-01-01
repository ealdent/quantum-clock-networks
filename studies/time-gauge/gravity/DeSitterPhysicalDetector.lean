import DeSitterPhysicalEvolution
import GowdyDetector

/-! # Binary observations with no external spatial origin

The displacement alone generally changes the total momentum. Its
interference effect on the fixed sector is independent of the chosen
spatial origin. Zero extension is a translation-commuting effect on
the full space with identical statistics on physical inputs. -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

open Binary

variable (e : Catalog)
abbrev Observable := ↥(fixed e) →ₗ[ℂ] ↥(fixed e)

def extend (A : Observable e) : Space →ₗ[ℂ] Space :=
  (fixed e).subtype.comp (A.comp (fixed e).orthogonalProjection.toLinearMap)

theorem extend_apply (A : Observable e) (x : Space) :
    extend e A x = (A ((fixed e).orthogonalProjection x)).val := rfl

theorem extend_fixed (A : Observable e) (x : fixed e) : extend e A x.val = (A x).val := by
  rw [extend_apply,Submodule.orthogonalProjection_mem_subspace_eq_self]

theorem extend_prob (A : Observable e) (x : Space) :
    prob (extend e A) x = prob A ((fixed e).orthogonalProjection x) := by
  rw [prob,extend_apply,prob,Submodule.inner_orthogonalProjection_eq_of_mem_right]

theorem extend_effect {A : Observable e} (ha : Effect A) : Effect (extend e A) := by
  intro x
  rw [extend_prob]
  exact ⟨(ha _).1,(ha _).2.trans (pow_le_pow_left₀ (norm_nonneg _)
    ((fixed e).norm_orthogonalProjection_apply_le x) 2)⟩

theorem project_shift (u : Point) (x : Space) :
    (fixed e).orthogonalProjection (shift e u x) = (fixed e).orthogonalProjection x := by
  apply ext_inner_right ℂ
  intro y
  rw [Submodule.inner_orthogonalProjection_eq_of_mem_right,
    Submodule.inner_orthogonalProjection_eq_of_mem_right]
  exact (congrArg (fun v => ⟪shift e u x,v⟫_ℂ) (y.property u).symm).trans
    ((shift e u).inner_map_map x y.val)

theorem extend_invariant (A : Observable e) (u : Point) (x : Space) :
    shift e u (extend e A x) = extend e A (shift e u x) := by
  rw [extend_apply,extend_apply,project_shift]
  exact (A _).property u

def detector (i : ℕ) (z : Weyl.Label) : Observable e :=
  Binary.test (fixed e).subtypeₗᵢ (Physical.Local i z)

theorem detector_effect (i : ℕ) (z : Weyl.Label) : Effect (detector e i z) :=
  test_effect (fixed e).subtypeₗᵢ (Physical.Local i z)

theorem detector_inner (i : ℕ) (z : Weyl.Label) (x y : fixed e) :
    ⟪x,detector e i z y⟫_ℂ =
      ⟪splitter (fixed e).subtypeₗᵢ (Physical.Local i z) x,
        splitter (fixed e).subtypeₗᵢ (Physical.Local i z) y⟫_ℂ :=
  test_inner (fixed e).subtypeₗᵢ (Physical.Local i z) x y

theorem splitter_shift (i : ℕ) (z : Weyl.Label) (u : Point) (x : fixed e) :
    splitter (fixed e).subtypeₗᵢ (Physical.Local i (mix e u i z)) x =
      shift e u (splitter (fixed e).subtypeₗᵢ (Physical.Local i z) x) := by
  change (1/2:ℂ) • (x.val + Physical.Local i _ x.val) =
    shift e u ((1/2:ℂ) • (x.val + Physical.Local i z x.val))
  rw [map_smul,map_add,shift_local,x.property u]

theorem detector_invariant (i : ℕ) (z : Weyl.Label) (u : Point) :
    detector e i (mix e u i z) = detector e i z := by
  apply LinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [detector_inner,detector_inner,splitter_shift,splitter_shift,LinearIsometryEquiv.inner_map_map]

def probe (i : ℕ) (q p : ℝ) := detector e i ⟨q,p,0,0⟩

theorem probe_effect (i : ℕ) (q p : ℝ) : Effect (probe e i q p) := detector_effect e _ _

theorem probe_rule (i : ℕ) (q p : ℝ) {x : fixed e} (hx : ‖x‖ = 1) :
    prob (probe e i q p) x =
      (1+(⟪x.val,Physical.Local i ⟨q,p,0,0⟩ x.val⟫_ℂ).re)/2 := test_rule (fixed e).subtypeₗᵢ (Physical.Local i ⟨q,p,0,0⟩) hx

#print axioms extend_effect
#print axioms extend_invariant
#print axioms detector_effect
#print axioms detector_invariant
#print axioms probe_rule

end ADM.Quantum.HJ.Flow.DeSitter.Torus
