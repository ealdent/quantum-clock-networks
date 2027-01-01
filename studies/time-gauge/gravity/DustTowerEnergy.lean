import DustTowerEncoding
import DustDiagonal
import DustBounds

/-!
# A bounded Hamiltonian on the completion of all towers

The generator on the original space is represented by the same energy
coordinate in every tower. Its bounded extension is unique for this
chosen norm. The sign applies to total energy in the chosen band.
-/
noncomputable section
namespace DustEnergy.Towers
open MeasureTheory Filter
open scoped InnerProductSpace
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {W : Type} [AddCommGroup W] [Module ℂ W] {H : Module.End ℂ W}
variable (T : Towers H) (B : Band)

def energy : T.Space B →L[ℂ] T.Space B := T.diagonal B B.energy

theorem component_energy (f : T.Space B) (i : T.Index) :
    T.component B i (T.energy B f) = B.energy (T.component B i f) :=
  T.component_diagonal B _ _ _

theorem intertwines (x : W) : T.encode B (H x) = T.energy B (T.encode B x) := by
  apply T.ext B
  intro i
  rw [T.component_energy, T.component_encode, T.component_encode, T.row_raise, B.energy_realize]

theorem energy_selfAdjoint : IsSelfAdjoint (T.energy B) := by
  change star (T.diagonal B B.energy) = T.diagonal B B.energy
  rw [T.diagonal_star, B.energy_selfAdjoint.star_eq]

theorem energy_bound : ‖T.energy B‖ ≤ -B.lo :=
  (T.diagonal_bound B B.energy).trans B.energy_bound

theorem unique_extension (A : T.Space B →L[ℂ] T.Space B)
    (h : ∀ x, A (T.encode B x) = T.encode B (H x)) : A = T.energy B := by
  have e : ⇑A = ⇑(T.energy B) :=
    (T.encode_dense B).equalizer A.continuous (T.energy B).continuous
      (funext fun x => (h x).trans (T.intertwines B x))
  exact DFunLike.coe_injective e

theorem symmetric (x y : W) : T.form B (H x) y = T.form B x (H y) := by
  rw [form, form, T.intertwines, T.intertwines]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (T.energy_selfAdjoint B) _ _

private theorem norm_integral (f : T.Space B) :
    ‖f‖ ^ 2 = ∫ i, RCLike.re ⟪f i, f i⟫_ℂ ∂Measure.count := by
  rw [integral_re (L2.integrable_inner f f), ← L2.inner_def, inner_self_eq_norm_sq]

theorem energy_bounds (f : T.Space B) :
    B.lo * ‖f‖ ^ 2 ≤ (⟪f, T.energy B f⟫_ℂ).re ∧
    (⟪f, T.energy B f⟫_ℂ).re ≤ B.hi * ‖f‖ ^ 2 := by
  let w (i : T.Index) := RCLike.re ⟪f i, f i⟫_ℂ
  let h (i : T.Index) := RCLike.re ⟪f i, T.energy B f i⟫_ℂ
  have iw : Integrable w Measure.count := (L2.integrable_inner (𝕜 := ℂ) f f).re
  have ih : Integrable h Measure.count := (L2.integrable_inner (𝕜 := ℂ) f (T.energy B f)).re
  have hp (i : T.Index) : B.lo * w i ≤ h i ∧ h i ≤ B.hi * w i := by
    have he : T.energy B f i = B.energy (f i) := T.component_energy B f i
    unfold w h
    rw [he, inner_self_eq_norm_sq]
    exact B.energy_bounds (f i)
  have he : (⟪f, T.energy B f⟫_ℂ).re = ∫ i, h i ∂Measure.count := by
    unfold h
    rw [integral_re (L2.integrable_inner f (T.energy B f)), ← L2.inner_def]
    rfl
  rw [he, T.norm_integral, ← integral_const_mul, ← integral_const_mul]
  exact ⟨integral_mono (iw.const_mul _) ih (fun i => (hp i).1),
    integral_mono ih (iw.const_mul _) (fun i => (hp i).2)⟩

theorem energy_negative (f : T.Space B) (hf : f ≠ 0) : (⟪f, T.energy B f⟫_ℂ).re < 0 :=
  (T.energy_bounds B f).2.trans_lt
    (mul_neg_of_neg_of_pos B.negative (sq_pos_of_pos (norm_pos_iff.mpr hf)))

theorem form_negative (x : W) (hx : x ≠ 0) : (T.form B x (H x)).re < 0 := by
  rw [form, T.intertwines]
  exact T.energy_negative B _ fun h => hx (T.encode_injective B (h.trans (map_zero _).symm))

theorem component_ne_zero (f : T.Space B) (hf : f ≠ 0) :
    ∃ i, T.component B i f ≠ 0 := by
  by_contra! h
  exact hf (T.ext B fun i => (h i).trans (map_zero _).symm)

theorem no_eigenvector (f : T.Space B) (hf : f ≠ 0) (z : ℂ) : T.energy B f ≠ z • f := by
  obtain ⟨i,hi⟩ := T.component_ne_zero B f hf
  intro e
  apply B.no_eigenvector _ hi z
  rw [← T.component_energy, e, map_smul]

#print axioms component_energy
#print axioms intertwines
#print axioms energy_selfAdjoint
#print axioms energy_bound
#print axioms unique_extension
#print axioms symmetric
#print axioms energy_bounds
#print axioms energy_negative
#print axioms form_negative
#print axioms no_eigenvector
end DustEnergy.Towers
