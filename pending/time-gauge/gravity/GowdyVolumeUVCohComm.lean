import GowdyVolumeUVCohClose
import GowdyVolumeUVCohProbe

/-! # Exact local commutator form on the closed radiation graph -/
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

def mixing (n : ℕ) : Radiation →L[ℂ] Radiation :=
  probe n 1 1 - probe n 0 0 - (2:ℂ) • probe n 0 2 - (2:ℂ) • probe n 0 1

def bracket (k b : ℝ) (n : ℕ) : Radiation →L[ℂ] Radiation :=
  ((shearRate (omega k n) b:ℂ)/4) • mixing n -
  ((omega k n:ℂ)*(Real.exp b:ℂ)) • probe n 0 1

theorem site_deriv (hk : k ≠ 0) (s b : ℝ) (f g : Word ground)
    (hf : ∀ n, ∃ z, f.val n = ray z) (hg : ∀ n, ∃ z, g.val n = ray z) (n : ℕ) :
    HasDerivAt (fun t => ⟪wave s b (Product.ket f) t k,
      probe n 0 1 (wave s b (Product.ket g) t k)⟫_ℂ)
        (Complex.I * ⟪Product.ket f,bracket k b n (Product.ket g)⟫_ℂ) b := by
  have hd := ((coeff_launch hk b hf n 0).inner ℂ
    (coeff_launch hk b hg n 1)).const_mul (rest f g n)
  simp only [RCLike.inner_apply,smoothSite_self] at hd
  convert hd using 1
  · ext1 t
    rw [probe_wave]
    ring
  · simp only [bracket,mixing,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      inner_sub_right,inner_smul_right,probe_ket,smoothRow,Nat.cast_zero,Nat.cast_one,
      Nat.reduceSub,Nat.reduceAdd,map_mul,map_neg,map_add,map_div₀,map_one,map_ofNat,
      map_zero,Complex.conj_ofReal,Complex.conj_I]
    ring

theorem comm_pairs (hk : k ≠ 0) (n : ℕ) (hx : (x,y) ∈ rowPairs s k b)
    (hz : (z,w) ∈ rowPairs s k b) :
    ⟪y,probe n 0 1 z⟫_ℂ = ⟪x,probe n 0 1 w + bracket k b n z⟫_ℂ := by
  have hd := (rowPairs_launch hk hx).inner ℂ
    (((probe n 0 1).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt b (rowPairs_launch hk hz))
  obtain ⟨f,hf,_,_,hx⟩ := hx
  obtain ⟨g,hg,_,_,hz⟩ := hz
  rw [(Prod.mk.inj hx).1] at hd ⊢
  rw [(Prod.mk.inj hz).1] at hd ⊢
  have h := hd.unique (site_deriv hk s b f g hf hg n)
  simp only [Function.comp_apply,show ∀ u, (probe n 0 1).restrictScalars ℝ u =
      probe n 0 1 u from fun _ => rfl,
    wave,sub_self,mul_zero,phase_zero,smoothTower_self,one_smul,map_smul,inner_smul_left,
    inner_smul_right,map_neg,Complex.conj_I,neg_neg] at h
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [inner_add_right]
  linear_combination h

theorem comm_graph (hk : k ≠ 0) (n : ℕ) (hx : (x,y) ∈ rowGraph s k b)
    (hz : (z,w) ∈ rowGraph s k b) :
    ⟪y,probe n 0 1 z⟫_ℂ = ⟪x,probe n 0 1 w + bracket k b n z⟫_ℂ :=
  comm_close (rowPairs s k b) _ _ (fun _ _ _ _ => comm_pairs hk n) hx hz

#print axioms site_deriv
#print axioms comm_pairs
#print axioms comm_graph

end ADM.Gowdy.VolumeUV.Coherence
