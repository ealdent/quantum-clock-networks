import TorusWaveReadAlternative

/-! # The mixed Einstein coefficient fixes a probe time independent of higher orders -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.WaveRead
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open InsideWave Short AntiWick.Infinite.Packet
variable {s c a d : ℝ} {u : Atlas s c} {i j k : Site} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

def cubic (u : Atlas s c) (i j k : Site) :=
  (-4/c)*leading u i j k/4

theorem cubic_ne (hn : leading u i j k ≠ 0) : cubic u i j k ≠ 0 :=
  div_ne_zero (mul_ne_zero (div_ne_zero (by norm_num) u.branch) hn) (by norm_num)

theorem coefficient (ha : Window u a) (t : Triad i j k) (hn : leading u i j k ≠ 0) :
    Tendsto (fun d => tone u i j k d/d^3) (𝓝[>] 0) (𝓝 (cubic u i j k)) := by
  have h := (cube_limit ha t.distinct.1 k).mono_left (nhdsGT_le_nhdsNE _)
  refine ((h.const_mul (-4/c)).div_const 4).congr' ?_
  filter_upwards [eventually_test ha t hn] with d hd
  rw [← contrast,← splitting hd,tone]
  ring

theorem dark {ν : ℝ} (hw : ν ≠ 0) : fringe ν (halfPeriod ν) = 0 := by
    have hg : |ν| * halfPeriod ν = Real.pi := mul_div_cancel₀ _ (abs_ne_zero.mpr hw)
    rw [fringe]
    have hz : Real.cos (ν * halfPeriod ν) = -1 := by
      rcases hw.lt_or_gt with hn|hn
      · rw [abs_of_neg hn,neg_mul] at hg
        rw [← Real.cos_neg,hg,Real.cos_pi]
      · rw [abs_of_pos hn] at hg
        rw [hg,Real.cos_pi]
    rw [hz]; norm_num

theorem leading_scan (ha : Window u a) (t : Triad i j k) (hn : leading u i j k ≠ 0)
    (v : ℝ) : Tendsto (fun d => fringe (tone u i j k d) (v/d^3))
      (𝓝[>] 0) (𝓝 (fringe (cubic u i j k) v)) := by
  have hh : Continuous (fun x : ℝ => fringe x v) := by unfold fringe; fun_prop
  have h := (hh.tendsto _).comp (coefficient ha t hn)
  refine h.congr (fun d => ?_)
  simp only [Function.comp_apply,fringe,div_mul_eq_mul_div,mul_div_assoc]

#print axioms coefficient
#print axioms dark
#print axioms leading_scan

end ADM.Quantum.TorusAtlas.Clip.WaveRead
