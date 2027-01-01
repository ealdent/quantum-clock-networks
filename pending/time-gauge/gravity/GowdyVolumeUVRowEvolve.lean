import GowdyVolumeUVRowSymmetry
import GowdyVolumeUVCloseRow

/-! # The moving state and its velocity belong to the instantaneous graph -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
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

variable {y : Radiation}

/-- Approximation in both components of the energy graph. Keep the
infinite velocity tail even on the finite words. -/
theorem row_evolved (s b : ℝ) (hk : k ≠ 0) (hf : ∀ n, ∃ z, f.val n = ray z)
    {V : ℕ → Op Oscillator} {P : Op Radiation}
    (hc : ∀ x, Tendsto (fun N => cutoff ground V N x) atTop (𝓝 (P x)))
    (hr : ∀ n, ∃ z, V n (f.val n) = ray z)
    (hy : Tendsto (fun N => ∑ n ∈ Finset.range N,
      P (slot f n ((V n).symm (rowAt k b n (V n (f.val n)))))) atTop (𝓝 y)) :
    (P (Product.ket f),energyAt s k (P (Product.ket f)) y) ∈ rowGraph s k b := by
  obtain ⟨_,hx,_⟩ := row_launch hk b hf
  obtain ⟨z,hz,he⟩ := VolumeUVProduct.row_approx
    (h := ground) (f := f) (R := rowAt k b) hc hx hy
  have ht := hc (Product.ket f)
  have ha := ((ht.const_smul ((k:ℂ)*s*Complex.I)).add hz).const_smul Complex.I
  refine (rowGraph_closed s k b).mem_of_tendsto (ht.prodMk_nhds ha)
    (Eventually.of_forall fun N => rowGraph_mem ?_)
  let g := Product.change (Finset.range N) V f
  have hg (n : ℕ) : ∃ z, g.val n = ray z := by
    unfold g
    rw [Product.change_apply]
    split
    · exact hr n
    · exact hf n
  refine ⟨g,hg,z N,he N,?_⟩
  rw [Product.cutoff_ket]
  rfl

theorem regular_row (s a b : ℝ) (hk : k ≠ 0) (hf : ∀ n, ∃ z, f.val n = ray z)
    (hy : Tendsto (fun N => ∑ n ∈ Finset.range N, inserted k a b f n) atTop (𝓝 y)) :
    (smoothTower k a b (Product.ket f),
      energyAt s k (smoothTower k a b (Product.ket f)) y) ∈ rowGraph s k b := by
  refine row_evolved s b hk hf (smoothTower_tendsto k a b) ?_ hy
  intro n
  obtain ⟨z,hz⟩ := hf n
  rw [hz,smoothSite_ray hk]
  exact ⟨⟨spin (omega k n) a b z.val,spin_det (omega k n) a b z⟩,rfl⟩

theorem row_wave (s a b : ℝ) (hk : k ≠ 0) (hf : ∀ n, ∃ z, f.val n = ray z)
    (hy : Tendsto (velocity s k a b f) atTop (𝓝 y)) :
    (wave s a (Product.ket f) b k,Complex.I • y) ∈ rowGraph s k b := by
  obtain ⟨v,hv,_⟩ := tower_strong hk a b hf
  let p := phase (k*(s*b-s*a))
  have ht : Tendsto (velocity s k a b f) atTop
      (𝓝 ((p*((k:ℂ)*s*Complex.I)) • smoothTower k a b (Product.ket f) + p • v)) :=
    tendsto_const_nhds.add (hv.const_smul p)
  rw [tendsto_nhds_unique hy ht, mul_smul,← smul_add,smul_comm Complex.I p]
  exact (rowGraph s k b).smul_mem p (regular_row s a b hk hf hv)

#print axioms row_evolved
#print axioms regular_row
#print axioms row_wave

end ADM.Gowdy.VolumeUV
