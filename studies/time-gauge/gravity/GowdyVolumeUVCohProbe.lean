import GowdyVolumeUVRowHamiltonian
import GowdyProductEntry
import GowdyProductEntryCov

/-! # One-site matrix elements between two product trajectories -/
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

def probe (n i j : ℕ) : Radiation →L[ℂ] Radiation := entry ground n (ket i) (ket j)

def rest (f g : Word ground) (n : ℕ) :=
  ⟪slot f n ground.val,slot g n ground.val⟫_ℂ

theorem coord (j : ℕ) (v : Oscillator) : ⟪ket j,v⟫_ℂ = v j := coordinate_apply j v

theorem probe_ket (f g : Word ground) (n i j : ℕ) :
    ⟪Product.ket f,probe n i j (Product.ket g)⟫_ℂ =
      rest f g n * conj (f.val n i) * g.val n j := by
  rw [probe,entry_ket,inner_smul_right,Product.slot_apply,Product.inner_fill_right,
    ← inner_conj_symm _ (ket i),coord,coord,rest,Product.slot_apply,Product.slot_apply]
  ring

theorem probe_wave (f g : Word ground) (s k a b : ℝ) (n i j : ℕ) :
    ⟪wave s a (Product.ket f) b k,probe n i j (wave s a (Product.ket g) b k)⟫_ℂ =
      rest f g n * conj (smoothSite k a b n (f.val n) i) *
        smoothSite k a b n (g.val n) j := by
  let V := smoothSite k a b n
  let W := phased (k*(s*b-s*a)) (smoothTower k a b)
  have he (y : Radiation) :
      probe n i j (W y) = W (entry ground n (V.symm (ket i)) (V.symm (ket j)) y) := by
    rw [probe,phased_apply,map_smul,Product.entry_cov ground _ _
      (smoothTower_tendsto k a b)]
    rfl
  change ⟪W (Product.ket f),probe n i j (W (Product.ket g))⟫_ℂ = _
  rw [he,W.inner_map_map,entry_ket,inner_smul_right,Product.slot_apply,
    Product.inner_fill_right,← V.inner_map_eq_flip,V.symm.inner_map_eq_flip,
    LinearIsometryEquiv.symm_symm,← inner_conj_symm _ (ket i),coord,coord,
    rest,Product.slot_apply,Product.slot_apply]
  unfold V
  ring

theorem coeff_launch (hk : k ≠ 0) (b : ℝ) (hf : ∀ n, ∃ z, f.val n = ray z) (n j : ℕ) :
    HasDerivAt (fun t => smoothSite k b t n (f.val n) j)
      (smoothRow (omega k n) b (f.val n) j) b := by
  obtain ⟨z,hz⟩ := hf n
  rw [hz]
  simpa only [smoothSite_self] using (smooth_site_jacobi hk b b n z).coeff j

#print axioms coord
#print axioms probe_ket
#print axioms probe_wave
#print axioms coeff_launch

end ADM.Gowdy.VolumeUV.Coherence
