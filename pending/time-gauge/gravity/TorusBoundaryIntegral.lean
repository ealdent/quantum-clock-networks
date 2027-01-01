import TorusBoundarySign
import TorusClipFlow

/-! # Strict signed finite differences persist after integrating in scale -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Boundary
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite.Signal (third third_cont inject inject_derivative inject_origin third_of_force)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable {S : Finset Site}

open MeasureTheory
variable {r t σ : ℝ}

theorem square_integral (G : ℝ → ℝ → ℝ → ℝ)
    (hg : ∀ x y, IntervalIntegrable (fun v => G v x y) volume r t) :
    (∫ v in r..t, square (G v)) = square (fun x y => ∫ v in r..t, G v x y) := by
  simp only [square]
  rw [intervalIntegral.integral_sub ((hg 1 1).sub (hg (-1) 1))
    ((hg 1 (-1)).sub (hg (-1) (-1))),intervalIntegral.integral_sub (hg 1 1) (hg (-1) 1),
    intervalIntegral.integral_sub (hg 1 (-1)) (hg (-1) (-1))]

theorem cube_integral (F : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hf : ∀ x y z, IntervalIntegrable (fun v => F v x y z) volume r t) :
    (∫ v in r..t, cube (F v)) = cube (fun x y z => ∫ v in r..t, F v x y z) := by
  have hs (z : ℝ) : IntervalIntegrable (fun v => square (fun x y => F v x y z)) volume r t :=
    ((hf 1 1 z).sub (hf (-1) 1 z)).sub ((hf 1 (-1) z).sub (hf (-1) (-1) z))
  simp only [cube]
  rw [intervalIntegral.integral_sub (hs 1) (hs (-1)),
    square_integral (fun v x y => F v x y 1) (fun x y => hf x y 1),
    square_integral (fun v x y => F v x y (-1)) (fun x y => hf x y (-1))]

theorem integral_signed (F : ℝ → ℝ → ℝ → ℝ → ℝ) (h : r < t)
    (hc : ∀ x y z, ContinuousOn (fun v => F v x y z) (Icc r t))
    (hp : ∀ v ∈ Icc r t, 0 < σ * cube (F v)) :
    0 < σ * cube (fun x y z => ∫ v in r..t, F v x y z) := by
  have hi : ∀ x y z, IntervalIntegrable (fun v => F v x y z) volume r t := by
    intro x y z
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h.le]
    exact hc x y z
  rw [← cube_integral F hi,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_pos h
  · have hs (z : ℝ) : ContinuousOn (fun v => square (fun x y => F v x y z)) (Icc r t) :=
      ((hc 1 1 z).sub (hc (-1) 1 z)).sub ((hc 1 (-1) z).sub (hc (-1) (-1) z))
    exact continuousOn_const.mul ((hs 1).sub (hs (-1)))
  · exact fun v hv => (hp v (Ioc_subset_Icc_self hv)).le
  · exact ⟨r,left_mem_Icc.mpr h.le,hp r (left_mem_Icc.mpr h.le)⟩

def integrated (u : Atlas s c) (ha : 0 < a) (r t : ℝ) (i j k : Site) (w x y z : ℝ) :=
  ∫ v in r..t, u.H (endpoint ha i j k w v x y z)

theorem endpoint_signed {i j k : Site} (hs : Signed u a i j k σ)
    (h : r < t) (hc : ∀ v ∈ Icc r t, |v-s| ≤ a) {w : ℝ} (hw : |w| ≤ 1) :
    0 < σ * cube (integrated u hs.window.pos r t i j k w) := by
  let ha := hs.window.pos
  refine integral_signed (fun v x y z => u.H (endpoint ha i j k w v x y z)) h ?_
    (fun v hv => cube_signed hs (hc v hv) hw)
  intro x y z
  have he : Continuous (fun v => endpoint ha i j k w v x y z) :=
    continuous_id.prodMk continuous_const
  exact hs.window.cont.comp (weaken.continuous.comp he).continuousOn
    fun v hv => mem_compactSet (endpoint_mem ha i j k (hc v hv) w x y z)

#print axioms integral_signed
#print axioms endpoint_signed

end ADM.Quantum.TorusAtlas.Clip.Boundary
