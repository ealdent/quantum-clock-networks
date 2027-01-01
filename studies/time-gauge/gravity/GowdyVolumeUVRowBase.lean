import GowdyVolumeUVGenerator
import GowdyVolumeUVSymmGraph

/-! # Instantaneous oscillator rows specify a closed graph without any propagator -/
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

def rowAt (k b : ℝ) (n : ℕ) (x : Oscillator) : Oscillator :=
  ∑' j : ℕ, smoothRow (omega k n) b x j • ket j

def rowSum (k b : ℝ) (f : Word ground) (N : ℕ) :=
  ∑ n ∈ Finset.range N, slot f n (rowAt k b n (f.val n))

def energyAt (s k : ℝ) (x y : Radiation) : Radiation :=
  Complex.I • (((k:ℂ)*s*Complex.I) • x + y)

/-- The signed scale drift and the instantaneous Jacobi rows. The
existence of the radiation sum is part of the graph condition. -/
def rowPairs (s k b : ℝ) : Set (Radiation × Radiation) :=
  {p | ∃ f : Word ground, (∀ n, ∃ z, f.val n = ray z) ∧ ∃ y : Radiation,
    Tendsto (rowSum k b f) atTop (𝓝 y) ∧ p = (Product.ket f,energyAt s k (Product.ket f) y)}

def rowGraph (s k b : ℝ) : Submodule ℂ (Radiation × Radiation) :=
  (Submodule.span ℂ (rowPairs s k b)).topologicalClosure

theorem energy_split (s k : ℝ) (x y : Radiation) :
    energyAt s k x y = (-(k:ℂ)*s) • x + Complex.I • y := by
  rw [energyAt,smul_add,smul_smul,
    show Complex.I*((k:ℂ)*s*Complex.I) = -(k:ℂ)*s by
      rw [mul_left_comm,Complex.I_mul_I]; ring]

theorem row_launch (hk : k ≠ 0) (b : ℝ) (hf : ∀ n, ∃ z, f.val n = ray z) :
    ∃ y, Tendsto (rowSum k b f) atTop (𝓝 y) ∧
      HasDerivAt (fun t => smoothTower k b t (Product.ket f)) y b := by
  have hd (n : ℕ) : HasDerivAt (fun t => smoothSite k b t n (f.val n))
      (rowAt k b n (f.val n)) b := by
    have h := site_strong hk b b hf n
    simp only [siteSpeed,smoothSite_self] at h
    exact h
  exact smooth_word hk b f _ hd

theorem rowPairs_launch (hk : k ≠ 0) {x z : Radiation} (hp : (x,z) ∈ rowPairs s k b) :
    HasDerivAt (fun t => wave s b x t k) ((-Complex.I) • z) b := by
  obtain ⟨f,hf,y,hy,hz⟩ := hp
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz
  obtain ⟨_,hy',hd⟩ := row_launch hk b hf
  obtain rfl := tendsto_nhds_unique hy' hy
  have ht := (affine_deriv s b k b).smul hd
  rw [energyAt,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  refine ht.congr_deriv ?_
  simp only [smoothTower_self,sub_self,mul_zero,phase_zero,one_smul,one_mul,add_comm]

#print axioms rowAt
#print axioms rowSum
#print axioms energyAt
#print axioms rowPairs
#print axioms rowGraph
#print axioms energy_split
#print axioms row_launch
#print axioms rowPairs_launch

end ADM.Gowdy.VolumeUV
