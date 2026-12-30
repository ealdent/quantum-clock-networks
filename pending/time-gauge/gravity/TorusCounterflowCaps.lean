import TorusCounterflowWeights

/-! # Exact finite particle and frequency budgets on both arms simultaneously -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Counterflow
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory TorusSpace
open Charge (outside wave budget radius)
open Sector (Supported carrier carrier_iff Restricted vacuumSet)
open TorusAtlas.Clip.Defect (Escaped Regular)
open TorusAtlas.Clip.Boundary (particles)
open TorusRead (balanced balanced_unit)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window domain domain_iff)
open Chart (canonical)
variable {s c a r h : ℝ} {u : Atlas s c}

open Cost (freq)

theorem freq_low : wave (axis 0) = 1 := by
  simp [wave,LatticeTT.freq,LatticeTT.freqSq,axis]

theorem freq_high (n : ℕ) : wave (axisN n) = n+2 := by
  simp [wave,LatticeTT.freq,LatticeTT.freqSq,axisN,Real.sqrt_sq (show (0:ℝ) ≤ n+2 by positivity)]

theorem exact_budgets (n : ℕ) (b : Bool) (h : ℝ) :
    (occ n b).card = n+3 ∧ budget freq (h,occ n b) = 2*h*(n+2) := by
  constructor
  · simp [occ,Multiset.card_nsmul]
  simp [budget,occ,Multiset.map_nsmul,Multiset.sum_nsmul,low,high,Cost.freq_wave,
    freq_low,freq_high]
  ring

theorem hard_caps (hr : 0 < r) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z : ℂ, ‖z‖ = 1 → ∀ μ : AllOcc, (pair r z h).val μ ≠ 0 →
      (μ.card:ℝ) * h ≤ r^2 ∧ budget freq (h,μ) ≤ 2*r^2 := by
  filter_upwards [self_mem_nhdsWithin,rounded hr] with h hh hb z hz μ hm
  have hh' : 0 < h := hh
  have occ_bound (b : Bool) : ((occ (level r h) b).card:ℝ) * h ≤ r^2 ∧
      budget freq (h,occ (level r h) b) ≤ 2*r^2 := by
    rw [(exact_budgets _ b h).1,(exact_budgets _ b h).2,Nat.cast_add,Nat.cast_ofNat]
    unfold massAt at hb
    constructor <;> linarith [hb.2]
  by_cases ht : μ = occ (level r h) true
  · exact ht.symm ▸ occ_bound true
  by_cases hf : μ = occ (level r h) false
  · exact hf.symm ▸ occ_bound false
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr hm)
  rw [weights r h hz,if_neg ht,if_neg hf,add_zero] at hn
  exact (hn rfl).elim

#print axioms exact_budgets
#print axioms hard_caps

end ADM.Quantum.AntiWick.Infinite.Packet.Counterflow
