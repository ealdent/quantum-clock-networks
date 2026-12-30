import TorusClipProfilesSmooth
import TorusClipProfilesBlocks
import TorusClipProfilesRadial

/-! # Globally bounded first and second derivatives of each finite profile

The bound can depend on the retained sites through their normalization.
There is no uniform-in-cutoff claim.
-/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip
open TorusSpace Filter Set
open LatticeCharge (Site idx)
open TorusModuli (Input)
open LatticeAtlas (envelope envelope_pos)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

private theorem single_reduce {a : ℝ} (ha : 0 < a) :
    ProfileReduction (single a) := by
  refine ProfileReduction.radial (Q := fun x : ℝ => x^2 / a^2) (by fun_prop) ?_ a ha.le ?_
  · intro k y
    simp only [smul_eq_mul,mul_pow,mul_div_assoc]
  · intro y hy
    rw [Real.norm_eq_abs]
    refine le_of_sq_le_sq ?_ ha.le
    rw [sq_abs]
    simpa only [one_mul] using (div_le_iff₀ (pow_pos ha 2)).mp hy

private theorem compress_reduce {a : ℝ} (ha : 0 < a) (i : Site) :
    ProfileReduction (compress a i) := by
  have he := envelope_pos (idx i 0)
  refine ProfileReduction.radial (Q := fun y : Plane => sqLength (normalize i y) / a^2)
    (by unfold sqLength normalize; fun_prop) ?_ (a * envelope (idx i 0))
    (mul_nonneg ha.le he.le) ?_
  · intro k y
    simp only [sqLength,normalize,Pi.smul_apply,smul_eq_mul]
    ring
  · intro y hy
    have hy' : sqLength (normalize i y) ≤ a^2 := by
      simpa only [one_mul] using (div_le_iff₀ (pow_pos ha 2)).mp hy
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg ha.le he.le)).mpr fun j => ?_
    have hsq : (normalize i y j)^2 ≤ sqLength (normalize i y) := by
      fin_cases j <;> simp [sqLength] <;> positivity
    have hh : |normalize i y j| ≤ a :=
      le_of_sq_le_sq (by rw [sq_abs]; exact hsq.trans hy') ha.le
    rw [normalize,abs_div,abs_of_pos he] at hh
    rw [Real.norm_eq_abs]
    exact (div_le_iff₀ he).mp hh

private theorem localCoord_reduce {a : ℝ} (ha : 0 < a) (S : Finset Site) :
    ProfileReduction (localCoord (S := S) a) := by
  have h := ProfileReduction.pi (ι := Fin 5) (f := fun _ => single a)
    (fun _ => single_reduce ha)
  have g := ProfileReduction.pi (ι := ↥S) (f := fun i => compress a i.val)
    (fun i => compress_reduce ha i.val)
  exact h.prod g

/-- Both Frechet derivatives are uniformly bounded on the whole input space
for every fixed finite section and every strictly positive clipping radius. -/
theorem restrict_bounded {a : ℝ} (ha : 0 < a) (S : Finset Site) :
    ∃ C : ℝ, ∀ x, ‖fderiv ℝ (restrict (S := S) a) x‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (restrict (S := S) a)) x‖ ≤ C := by
  have h := localCoord_reduce ha S
  have hR : ProfileReduction (restrict (S := S) a) :=
    ProfileReduction.ident.prod (h.prod h)
  exact hR.bounded (restrict_smooth a S)

#print axioms restrict_smooth
#print axioms restrict_bounded

end ADM.Quantum.TorusAtlas.Clip
