import GowdyOperatorWords
import Mathlib.Analysis.InnerProductSpace.Subspace

/-!
# Two-quanta excitations at vacant sites
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Renorm Product Physical
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

/-- The normalization is for the pair of real oscillators together. -/
def burst (w : Modes) (i : ℕ) : Sector := (1/2:ℂ) • slot (pack w) i pairedTwo

theorem vacant (w : Modes) (i : ℕ) (hi : w.val i = origin) :
    (pack w).val i = Position₂.h.val := by
  change coherent _ = vacuum₂
  rw [hi,coherent_origin]

theorem burst_self (w : Modes) (i : ℕ) (hi : w.val i = origin) :
    ⟪burst w i,burst w i⟫_ℂ = 1 := by
  have h := fill_self (pack w) i
  rw [vacant w i hi] at h
  rw [burst,inner_smul_left,inner_smul_right,slot_apply,inner_fill,h,pairedTwo_norm]
  have hg := gen_inner w
  rw [gen] at hg
  rw [hg]
  norm_num [map_ofNat]

theorem burst_distinct (w : Modes) (i j : ℕ) (hj : w.val j = origin) (hne : i ≠ j) :
    ⟪burst w i,burst w j⟫_ℂ = 0 := by
  rw [burst,burst,inner_smul_left,inner_smul_right,slot_apply,slot_apply,inner_fill_right]
  have h : (fill (pack w) i pairedTwo).val j = vacuum₂ := by
    simp only [fill,if_neg hne.symm,vacant w j hj]
    rfl
  rw [h,pairedTwo_orthogonal]
  ring

theorem burst_orthonormal (w : Modes) (N : ℕ) (hN : ∀ i ≥ N, w.val i = origin) :
    Orthonormal ℂ (fun i => burst w (i+N)) := by
  rw [orthonormal_iff_ite]
  intro i j
  by_cases h : i = j
  · subst j
    rw [if_pos rfl,burst_self w _ (hN _ (Nat.le_add_left _ _))]
  · rw [if_neg h]
    exact burst_distinct w _ _ (hN _ (Nat.le_add_left _ _)) (by omega)

theorem burst_sum (w : Modes) {u : ℕ → ℂ} (hu : Summable fun i => ‖u i‖^2) :
    Summable (fun i => u i • burst w i) := by
  obtain ⟨N,hN⟩ := w.property
  apply (summable_nat_add_iff N).mp
  exact ((burst_orthonormal w N hN).orthogonalFamily.summable_iff_norm_sq_summable
    (fun i => u (i+N))).mpr ((summable_nat_add_iff N).mpr hu)

theorem vacant_action (F : Form) (c : ℝ) (w : Modes) (i : ℕ) (hi : w.val i = origin) :
    localAct F c w i = (2 * ((F.mean - c : ℝ):ℂ)) • gen w + (2 * F.pair) • burst w i := by
  have h : slot (pack w) i vacuum₂ = gen w := by
    have h := slot_self (pack w) i
    rw [vacant w i hi] at h
    exact h
  rw [localAct,hi,siteEnergy_origin,map_add,map_smul,map_smul,h,burst,Complex.ofReal_sub]
  module

/-- One independent unit vector in the physical space at each frequency. -/
def excitation (i : ℕ) := burst rest i

theorem excitation_orthonormal : Orthonormal ℂ excitation :=
  burst_orthonormal rest 0 (fun _ _ => rfl)

theorem vacuum_orthogonal (i : ℕ) : ⟪vacuumKet,excitation i⟫_ℂ = 0 := by
  rw [excitation,burst,pack_rest,vacuumKet,inner_smul_right,slot_apply,inner_fill_right]
  have h : (reference Position₂.h).val i = vacuum₂ := rfl
  rw [h,pairedTwo_orthogonal]
  ring

theorem excitation_fixed (i : ℕ) (θ : ℕ → ℝ) : rotate θ (excitation i) = excitation i := by
  have h : Position₂.rotated θ (reference Position₂.h) = reference Position₂.h :=
    Subtype.ext (funext fun j => R_vacuum (θ j))
  rw [excitation,burst,pack_rest,map_smul,rotate_slot,h,pairedTwo_rot]

def physicalPair (i : ℕ) : fixed :=
  ⟨excitation i,fun δ => excitation_fixed i (angles δ)⟩

theorem physicalPair_orthonormal : Orthonormal ℂ physicalPair := by
  rw [orthonormal_iff_ite]
  exact orthonormal_iff_ite.mp excitation_orthonormal

theorem rest_action (F : Form) (c : ℝ) (i : ℕ) :
    localAct F c rest i =
    (2 * ((F.mean - c : ℝ):ℂ)) • vacuumKet + (2 * F.pair) • excitation i := by
  rw [vacant_action F c rest i rfl,gen_rest]
  rfl

#print axioms burst_orthonormal
#print axioms burst_sum
#print axioms vacant_action
#print axioms excitation_orthonormal
#print axioms vacuum_orthogonal
#print axioms excitation_fixed
#print axioms physicalPair_orthonormal
#print axioms rest_action
end ADM.Gowdy.Operator
