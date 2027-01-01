import GowdySingleLocalGamma

/-! # The unexcited tower contributes a uniformly bounded vector

The scalar part depends on the prescribed subtraction. The orthogonal
pair part uses square summability of the accumulated traceless form.
-/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Renorm

abbrev Outside (S : Finset ℕ) := ↥((S : Set ℕ)ᶜ)

def quietPair (S : Finset ℕ) (r : ℝ) (i : Outside S) :=
  (1/2:ℂ) • slot (rings S r) i.val pairedTwo

theorem quiet_ortho (S : Finset ℕ) {r : ℝ} (hr : 1 ≤ r) :
    Orthonormal ℂ (quietPair S r) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hij : i = j
  · subst j
    have hp : ‖pairedTwo‖^2 = 4 := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),pairedTwo_norm]
      norm_num
    have hn : ‖pairedTwo‖ = 2 := by nlinarith only [hp,norm_nonneg pairedTwo]
    rw [if_pos rfl,inner_self_eq_norm_sq_to_K,quietPair,norm_smul,ring_slot_unit S hr,hn]
    norm_num
  have hji : j.val ≠ i.val := fun h => hij (Subtype.ext h.symm)
  have hj : (fill (rings S r) i.val pairedTwo).val j.val = vacuum₂ := by
    simpa only [fill,if_neg hji] using inactive (S:=S) (i:=j.val) j.property r
  rw [if_neg hij,quietPair,quietPair,inner_smul_left,inner_smul_right,
    slot_apply,slot_apply,inner_fill_right,hj,pairedTwo_orthogonal]
  ring

def quietScalar (A : Prescription) (S : Finset ℕ) (i : Outside S) :=
  (2:ℂ) * ((A.F i.val).mean - A.c i.val : ℝ)

def quietAmp (A : Prescription) (S : Finset ℕ) (i : Outside S) :=
  (2:ℂ) * (A.F i.val).pair

theorem quiet_scalar (A : Prescription) (S : Finset ℕ) : Summable (quietScalar A S) :=
  ((A.scalar.of_abs.mapL Complex.ofRealCLM).mul_left 2).subtype _

theorem quiet_amp (A : Prescription) (S : Finset ℕ) :
    Summable (fun i => ‖quietAmp A S i‖^2) := by
  have h := (A.pair.mul_left (‖(2:ℂ)‖^2)).subtype ((S : Set ℕ)ᶜ)
  exact h.congr (fun i => by rw [quietAmp,norm_mul,mul_pow]; rfl)

theorem quiet_sum (A : Prescription) (S : Finset ℕ) {r : ℝ} (hr : 1 ≤ r) :
    Summable (fun i => quietAmp A S i • quietPair S r i) :=
  ((quiet_ortho S hr).orthogonalFamily.summable_iff_norm_sq_summable _).mpr (quiet_amp A S)

def quiet (A : Prescription) (S : Finset ℕ) (r : ℝ) : Sector :=
  (∑' i, quietScalar A S i) • (prepared S r).val + ∑' i, quietAmp A S i • quietPair S r i

def quietBound (A : Prescription) (S : Finset ℕ) :=
  ‖∑' i, quietScalar A S i‖ + Real.sqrt (∑' i, ‖quietAmp A S i‖^2)

theorem quiet_bound (A : Prescription) (S : Finset ℕ) {r : ℝ} (hr : 1 ≤ r) :
    ‖quiet A S r‖ ≤ quietBound A S := by
  have hn : ‖∑' i, quietAmp A S i • quietPair S r i‖^2 = ∑' i, ‖quietAmp A S i‖^2 := by
    refine tendsto_nhds_unique ((quiet_sum A S hr).hasSum.norm.pow 2) ?_
    refine (quiet_amp A S).hasSum.congr' (Eventually.of_forall fun F => ?_)
    exact ((quiet_ortho S hr).orthogonalFamily.norm_sum _ F).symm
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  change ‖_ • (prepared S r).val‖ + _ = _
  rw [quietBound,norm_smul,Submodule.norm_coe,prepared_unit S hr,mul_one,←hn,
    Real.sqrt_sq (norm_nonneg _)]

/-- The site action on the full product. -/
def gammaTerm (A : Prescription) (S : Finset ℕ) (r : ℝ) (i : ℕ) :=
  slot (rings S r) i (if i ∈ S then ringEnergy (A.F i) (A.c i) r
    else siteEnergy (A.F i) (A.c i) origin)

theorem quiet_term (A : Prescription) (S : Finset ℕ) (r : ℝ) (i : Outside S) :
    gammaTerm A S r i.val =
      quietScalar A S i • (prepared S r).val + quietAmp A S i • quietPair S r i := by
  have hi : i.val ∉ S := i.property
  have h : slot (rings S r) i.val vacuum₂ = (prepared S r).val := by
    rw [←inactive hi,slot_self]
    rfl
  rw [gammaTerm,if_neg hi,siteEnergy_origin,map_add,map_smul,map_smul,h,
    quietScalar,quietAmp,quietPair,Complex.ofReal_sub]
  module

theorem gamma_series (A : Prescription) (S : Finset ℕ) {r : ℝ} (hr : 1 ≤ r) :
    HasSum (gammaTerm A S r) (quiet A S r + ∑ i ∈ S, gammaTerm A S r i) := by
  apply (S.hasSum_compl_iff).mp
  exact (((quiet_scalar A S).hasSum.smul_const (prepared S r).val).add
    (quiet_sum A S hr).hasSum).congr_fun (quiet_term A S r)

#print axioms quiet_bound
#print axioms gamma_series

end ADM.Gowdy.Single
