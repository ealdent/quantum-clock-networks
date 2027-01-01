import GowdyVolumeCostTail
import GowdyVolumeTight

/-! # Necessary bound on every larger admissible action and its converse for transfer -/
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

def ComparableAction (u : Filter ι) (d e : ∀ i, Cut (A i)) (a b : ℝ) : Prop :=
  ∃ M : ℝ, ∀ᶠ i in u, |(e i).action a b - (d i).action a b| ≤ M

theorem bounded (hab : a ≤ b)
    (he : ∀ᶠ i in u, ∀ t ∈ Icc a b, (d i).amount t ≤ (e i).amount t)
    (hn : ∀ᶠ i in u, ‖X i‖ = 1) (hk : ScaleTight u X)
    (hl : LowerTight u (fun i => (d i).model) X a)
    (hr : UpperTight u (fun i => (d i).model) X b) :
    ComparableAction u d e a b := by
  obtain ⟨l,h₁⟩ := hl (1/8) (by norm_num)
  obtain ⟨r,h₂⟩ := hr (1/8) (by norm_num)
  obtain ⟨R,hR,h₃⟩ := hk (1/16) (by norm_num)
  refine ⟨2*(max r l-l)*R^2,?_⟩
  filter_upwards [he,hn,h₁,h₂,h₃] with i hi hx hp hq ht
  apply action_cost (d i) (e i) hab (le_max_right r l) hi hR.le hx ht hp
  have hm := slice_cone (d i).model (le_refl b)
    (show r ≤ max r l + 3/4*(b-b) by simp) (X i)
  change below (d i).model (X i) b r ≤ below (d i).model (X i) b (max r l) at hm
  linarith only [below_add (d i).model (X i) b r,
    below_add (d i).model (X i) b (max r l),hm,hq]

theorem transfer (hn : ∀ᶠ i in u, ‖X i‖ ≤ 1) (h : ComparableAction u d e 0 b) :
    Localized u (fun i => (d i).model) X b ↔ Localized u (fun i => (e i).model) X b := by
  obtain ⟨M,hM⟩ := h
  exact cut_iff e d b hn hM

#print axioms ComparableAction
#print axioms bounded
#print axioms transfer

end ADM.Gowdy.VolumeCost
