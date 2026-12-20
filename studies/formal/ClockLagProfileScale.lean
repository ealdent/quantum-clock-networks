import Formal.ClockLagShapeWindow

/-!
The first m entries of the geometric exam, viewed as fixed ratios of cosine deficits. Relate the scale-free degree problem to the exact port cost at every scale.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagProfile
open Readout Resonance Register Offset Apparatus Grouped

open SevenSteps (family population radius valid value gap steps listed short rate)
open PortPoly (skew)
open LagShape (Domain Level Test Least Rate)
open LotList (row moment)
open scoped Real
variable {a e m n k N D : ℕ} {δ t p u : ℝ} {T : Set ℝ} {f g : ℝ → ℝ → ℝ}
variable {W : Fin 4 → Fin m → ℕ}

def ratio (j : Fin m) : ℝ := (1/64:ℝ) * 2^j.val

def ratios (m : ℕ) := Set.range (@ratio m)

theorem scale (l : m ≤ 7) (j : Fin m) :
    ratio j = LagShape.ratio (j.castLE l) := by
  simp only [ratio,LagShape.ratio,SevenSteps.value,show (j.castLE l).val=j.val by rfl,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem domain (y : 0 < m) (l : m ≤ 7) : Domain family (ratios m) := by
  have d : PortCut.Ordered [1/10,4/5,3/10,3/5] := by
    norm_num [PortCut.Ordered,PortCut.Active,PortCut.minor,min_def,List.pairwise_cons]
  refine LagShape.domain d ?_ ⟨_,Set.mem_range_self (⟨0,y⟩:Fin m)⟩ (Set.finite_range _).isCompact
  rintro _ ⟨j,rfl⟩
  rw [scale l]
  exact ⟨lt_of_lt_of_le (by norm_num) (LagShape.admissible _).1,(LagShape.admissible _).2⟩

theorem nested (h : m ≤ k) : ratios m ⊆ ratios k := by
  rintro _ ⟨j,rfl⟩
  exact ⟨j.castLE h,rfl⟩

theorem schedule (l : m ≤ 7) (t : ℝ) :
    LagShape.steps (ratios m) t = LotList.first m l (PortRead.gain t/64) := by
  rw [LagShape.steps,ratios,← Set.range_comp,LotList.first]
  refine congrArg Set.range ?_
  funext j
  rw [Function.comp_apply,scale l,LagShape.step,SevenSteps.gap,LagShape.ratio]
  congr 2
  ring

theorem feasible (y : 0 < m) (l : m ≤ 7) (n : ℕ) :
    (∃ k, Rate family (ratios m) n k) ↔ LotList.cost m ≤ n := by
  have s : LagPower.Short 1 := ⟨one_pos,by linarith [Real.pi_gt_three]⟩
  rw [← LagShape.scale_free (domain y l) s,schedule l]
  exact (LotList.exam y l (LagShape.varied s) n).1

theorem shrink (r : Test family (ratios m) n k)
    (x : D ≤ m) (w : n ≤ N) (v : k ≤ a) : Test family (ratios D) N a := by
  obtain ⟨f,h,j⟩ := r
  exact ⟨f,h.raise w v,fun p i u b => j p i u (nested x b)⟩

end ClockNetwork.LagProfile
