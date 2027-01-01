import TorusSectorRadial

/-! # A finite-band signed reading with exact cancellation of the two vacuum offsets -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Sector
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open MeasureTheory Charge
open TorusAtlas.Clip.Defect (Escaped limitFilter Concentrated large_sections small_h)
open TorusQuantum (Mode)
variable {K : Set Labels} {ψ : ℝ → ↥neutral} {x : ↥neutral} {h C B : ℝ}

variable (S : Finset Site) (j : I) (q : ℝ)

def note (v : Mode S → ℝ) := ∑ i, v i ^ 2 * TorusQuantum.component j i

def gauge : Band (Mode S) where
  f v := min 1 |note S j v + q|
  cont := by unfold note; fun_prop
  range v := ⟨le_min zero_le_one (abs_nonneg _),min_le_left _ _⟩

theorem note_rad (z : Labels) : note S j (rad (embed S) z) = drift z S j := rfl

def meanLabel (h : ℝ) (μ : AllOcc) : Labels := fun i => (radius h i μ : ℂ)

theorem root_eq (h : ℝ) (μ : AllOcc) : root (embed S) h μ =
    rad (embed S) (meanLabel h μ) := by
  funext i
  simp only [rad,root,meanLabel,Complex.norm_real,Real.norm_eq_abs,radius,
    abs_of_nonneg (Real.sqrt_nonneg _)]

theorem note_root (hh : 0 ≤ h) (μ : AllOcc) :
    note S j (root (embed S) h μ) = h * inside S j μ := by
  rw [root_eq,note_rad,drift_eq,inside,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hs (i : AllMode) : radius h i μ ^ 2 = h * ((μ.count i : ℝ) + 1) :=
    Real.sq_sqrt (by positivity)
  simp only [paired,meanLabel,Complex.norm_real,Real.norm_eq_abs,sq_abs,hs]
  ring

def cost (h : ℝ) (μ : AllOcc) := min 1 |outside S j (h,μ) - q|

theorem cost_in (h : ℝ) (μ : AllOcc) : cost S j q h μ ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (abs_nonneg _),min_le_left _ _⟩

theorem sampled_eq (hh : 0 ≤ h) (x : ↥neutral) :
    sampled (embed S) (gauge S j q) h x = mean x (cost S j q h) := by
  apply mean_congr
  intro μ hm
  have he := Charge.partition S j μ
  rw [hm,Pi.zero_apply] at he
  simp only [gauge,cost,note_root S j hh,outside,eq_neg_of_add_eq_zero_left he,mul_neg]
  rw [show -(h * inside S j μ) - q = -(h * inside S j μ + q) by ring,abs_neg]

#print axioms root_eq
#print axioms note_root
#print axioms sampled_eq

end ADM.Quantum.AntiWick.Infinite.Packet.Sector
