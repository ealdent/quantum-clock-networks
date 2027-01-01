import GowdyVolumeCostRange
import GowdyVolumeCostCriterion
import GowdyVolumeEscape

/-! # Leading action forced by the two readings, with control on every subinterval -/
noncomputable section
namespace ADM.Gowdy.VolumeCost
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeEscape VolumeSubtract
open VolumeTight
open scoped InnerProductSpace ENNReal
variable {ι : Type*} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  {u : Filter ι} {A : ∀ i, Model (E i)} {X : ∀ i, Kin (E i)} {a b : ℝ}
  (d e : ∀ i, Cut (A i))

variable [∀ i, Nontrivial (E i)] {s : ι → ℝ}

/-- At bounded scale the leading action is fixed with bounded absolute error,
even for initial states correlating waves and scale arbitrarily. -/
theorem leading (hg : Grows u s A) (hab : a < b) (hn : ∀ᶠ i in u, ‖X i‖ = 1)
    (hk : ScaleTight u X) (hl : LowerTight u (fun i => (d i).model) X a)
    (hr : UpperTight u (fun i => (d i).model) X b) :
    ∃ c M : ℝ, 0 < c ∧ ∀ᶠ i in u,
      c * (s i)^2 - M ≤ (d i).action a b ∧
      (d i).action a b ≤ (optimal (A i)).action a b ∧
      (optimal (A i)).action a b ≤ (d i).action a b + M := by
  obtain ⟨D,hD,hc⟩ := hg a b hab
  obtain ⟨M,hM⟩ := bounded d (fun i => optimal (A i)) hab.le
    (Eventually.of_forall (fun i t _ => maximal (A i) (d i) t)) hn hk hl hr
  refine ⟨(b-a)*D,M,mul_pos (sub_pos.mpr hab) hD,?_⟩
  filter_upwards [hc,hM] with i hi hm
  have ht := optimal_gain (A i) hab.le hi
  have hu := (abs_le.mp hm).2
  exact ⟨by linarith only [hu,ht],action_le (d i) (optimal (A i)) hab.le
    (fun t _ => maximal (A i) (d i) t),by linarith only [hu]⟩

/-- Uniformly on subintervals, by nonnegativity of the unused action. -/
theorem subinterval {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Nontrivial E] (A : Model E) (d : Cut A) {r t : ℝ}
    (h₁ : a ≤ r) (h₃ : t ≤ b) :
    (optimal A).action r t - d.action r t ≤ (optimal A).action a b - d.action a b := by
  have h (x y z : ℝ) (e : Cut A) : e.action x y + e.action y z = e.action x z :=
    intervalIntegral.integral_add_adjacent_intervals (e.cont.intervalIntegrable _ _)
      (e.cont.intervalIntegrable _ _)
  have h₄ := action_le d (optimal A) h₁ (fun v _ => maximal A d v)
  have h₅ := action_le d (optimal A) h₃ (fun v _ => maximal A d v)
  linarith only [h₄,h₅,h a r t d,h a t b d,h a r t (optimal A),h a t b (optimal A)]

#print axioms leading
#print axioms subinterval

end ADM.Gowdy.VolumeCost
