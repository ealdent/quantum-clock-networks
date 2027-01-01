import GowdyVolumeUVCohTest

/-! # Signed pair quadrature and positive normalization as contractions -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Coherence
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}
open Product (Word slot reference)
variable {f : Word ground} {b L U : ℝ}


open Product (entry entry_ket entry_le entry_inner)
variable {x y z w : Radiation} {n : ℕ}

open ArealEnergy (integrable_norm_sq integral_norm_sq)
variable {X Y Z : State}


def spin (n : ℕ) : Radiation →L[ℂ] Radiation :=
  (Complex.I/2) • (probe n 0 1 - probe n 1 0)

theorem spin_le (n : ℕ) (x : Radiation) : ‖spin n x‖ ≤ ‖x‖ := by
  rw [spin,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,norm_smul,
    norm_div,Complex.norm_I,Complex.norm_ofNat]
  linarith [norm_sub_le (probe n 0 1 x) (probe n 1 0 x),probe_le n 0 1 x,probe_le n 1 0 x]

theorem spin_sym (n : ℕ) (x y : Radiation) : ⟪spin n x,y⟫_ℂ = ⟪x,spin n y⟫_ℂ := by
  simp only [spin,probe,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    inner_smul_left,inner_smul_right,inner_sub_left,inner_sub_right,entry_inner,
    map_div₀,Complex.conj_I,map_ofNat]
  ring

theorem spin_mean (n : ℕ) (x : Radiation) :
    ⟪x,spin n x⟫_ℂ = ((-(⟪x,probe n 0 1 x⟫_ℂ).im:ℝ):ℂ) := by
  have ht : ⟪x,probe n 1 0 x⟫_ℂ = conj ⟪x,probe n 0 1 x⟫_ℂ := by
    rw [inner_conj_symm,probe,probe,entry_inner]
  rw [spin,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,inner_smul_right,
    inner_sub_right,ht]
  generalize ⟪x,probe n 0 1 x⟫_ℂ = a
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  ring

def scalarTest {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →L[ℂ] E) (h : ∀ v, ‖A v‖ ≤ ‖v‖) (he : ∀ v w, ⟪A v,w⟫_ℂ = ⟪v,A w⟫_ℂ)
    (f : ℝ → ℝ) (hf : Continuous f) (hu : ∀ k, |f k| ≤ 1) : Test E where
  op k := (f k:ℂ) • A
  joint := by simp only [ContinuousLinearMap.smul_apply]; fun_prop
  le k v := by
    rw [ContinuousLinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu k)).trans (h v)
  sym k v w := by
    simp only [ContinuousLinearMap.smul_apply,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,he]

def detector (n : ℕ) := scalarTest (spin n) (spin_le n) (spin_sym n)
  weight weight_cont (fun k => (weight_le k).1)

def normalization : Test Radiation :=
  scalarTest (ContinuousLinearMap.id ℂ Radiation) (fun _ => le_rfl) (fun _ _ => rfl)
    (fun k => weight k * k) (weight_cont.mul continuous_id)
    (fun k => by rw [abs_mul]; exact (weight_le k).2.1)

#print axioms spin_le
#print axioms spin_sym
#print axioms spin_mean

end ADM.Gowdy.VolumeUV.Coherence
