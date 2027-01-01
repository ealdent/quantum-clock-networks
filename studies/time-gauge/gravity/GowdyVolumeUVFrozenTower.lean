import GowdyVolumeUVFrozenBound
import GowdyVolumeUVFrozenMeas
import GowdyVolumeUVFrozenRow
import GowdyVolumeUVRowEvolve

/-! # Strong motion with the oscillator coefficients held fixed -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Frozen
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


def family (k b t : ℝ) (n : ℕ) : Op Oscillator :=
  fixedSite (shearRate (omega k n) b) t

def fixedTower (k b t : ℝ) : Op Radiation :=
  if h : k ≠ 0 then implement ground (family k b t) (fixed_admissible h b t)
  else LinearIsometryEquiv.refl ℂ Radiation

theorem fixed_limit (hk : k ≠ 0) (b t : ℝ) (x : Radiation) :
    Tendsto (fun N => truncated b t k N x) atTop (𝓝 (fixedTower k b t x)) := by
  rw [fixedTower,dif_pos hk]
  exact implement_tendsto _ _ (fixed_admissible hk b t) _

theorem fixed_zero (k b : ℝ) (x : Radiation) : fixedTower k b 0 x = x := by
  unfold fixedTower
  split
  · exact VolumeUVProduct.implement_id _ _ _ (fun _ => fixedSite_zero _) _
  · rfl

theorem fixed_strong (hk : k ≠ 0) (b t : ℝ) (hf : ∀ n, ∃ z, f.val n = ray z) :
    ∃ y : Radiation, Tendsto (fun N => ∑ n ∈ Finset.range N,
      fixedTower k b t (slot f n ((family k b t n).symm
        (rowAt k b n (family k b t n (f.val n)))))) atTop (𝓝 y) ∧
      HasDerivAt (fun u => fixedTower k b u (Product.ket f)) y t := by
  have hd (n : ℕ) : HasDerivAt (fun u => family k b u n (f.val n))
      (rowAt k b n (family k b t n (f.val n))) t := by
    obtain ⟨z,hz⟩ := hf n
    rw [hz]
    exact frozen_strong (omega_ne hk n) b z t
  obtain ⟨w,hw,h0,he⟩ := fixed_over hk b (t-1) (t+1) (reference ground)
    (fun _ => ⟨vacLabel,ray_vacLabel.symm⟩)
  simp only [fixedTower,dif_pos hk]
  refine VolumeUVProduct.moving_word (V := family k b) (f := f)
    (d := fun n => rowAt k b n (family k b t n (f.val n))) (fixed_admissible hk b)
    (fun _ => fixedSite_time _) hd hw h0 ?_
  have ht : t ∈ Ioo (t-1) (t+1) := by constructor <;> linarith
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu using he u hu t (Ioo_subset_Icc_self ht)

theorem fixed_uniform (hk : k ≠ 0) (b L U : ℝ) (hf : ∀ n, ∃ z, f.val n = ray z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc L U, ∀ u ∈ Icc L U,
       ‖fixedTower k b t (Product.ket f) - fixedTower k b u (Product.ket f)‖ ≤ C * |t-u| := by
  obtain ⟨w,hw,h0,he⟩ := fixed_over hk b L U f hf
  have hn (n : ℕ) : ‖f.val n‖ = 1 := by
    obtain ⟨z,hz⟩ := hf n
    rw [hz,ray_norm]
  exact VolumeUVProduct.tower_lip (f := f) (V := family k b) hn
    (fun t => fixed_limit hk b t (Product.ket f)) hw h0 he

#print axioms fixed_limit
#print axioms fixed_zero
#print axioms fixed_strong
#print axioms fixed_uniform

end ADM.Gowdy.VolumeUV.Frozen
