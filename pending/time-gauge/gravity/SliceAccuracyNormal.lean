import SliceAccuracyDirection
import SliceConeClassification

/-! # A normal-field mismatch controls the corresponding ordered product -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Accuracy
open Pair Cone
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ι → Op E} {i j : ι} {S T : Finset ι} {r a b : ι → ℝ}
  {z : Jet} {F : ι → Frame} {i₀ : ι} {h : ℝ}
variable {R : Set (Row ι)} {k n : ℕ} {x : Row ι}

theorem forced_at (hz : z ∈ Multi.common F)
    (ht : ∀ T : Test F, T.z.1 = z.1 → raw T ∈ Controlled R 0)
    (hn : pick i j ∉ Controlled R (Fintype.card ι - 1)) :
    (F i).n z = (F j).n z ∧ (F i).g z.1 = (F j).g z.1 := by
  let r k := timeForm (F i) z ((F k).n z)
  let q k := pull (F i) z ((F k).n z)
  have hr (k : ι) : r k ≠ 0 := timeForm_ne (hz i) (hz k)
  have hd (l : Cov) (hl : l ≠ 0) : r i = r j ∧ l (q i) = l (q j) ∧
      l ((F i).up z l) = l ((F j).up z l) := by
    have hm (k : ι) := mass_pos (hz k) hl
    obtain ⟨h₀,h₁,h₂⟩ := Accuracy.identify hr (fun k => speeds (hr k) (hm k))
      (propagate hz ht i hl) hn
    rw [← h₀] at h₁ h₂
    exact ⟨h₀,recover_speeds (hr i) (hm i) (hm j) h₁ h₂⟩
  have he := (hd _ (ray_ne 0 0)).1
  have hq : q i = q j := by
    funext k
    have e := (hd _ (ray_ne k k)).2.1
    simp only [ray,axisCov,ContinuousLinearMap.add_apply,ContinuousLinearMap.proj_apply] at e
    linarith
  have hn' : (F i).n z = (F j).n z := by
    calc
      _ = r i • (F i).n z + z.2 (q i) := (split (hz i) _).symm
      _ = _ := by rw [he,hq]; exact split (hz i) _
  exact ⟨hn',recover_normal (hz i) (hz j) hn' (fun l hl => (hd l hl).2.2)⟩

theorem forced_label (ht : ∀ T : Test F, raw T ∈ Controlled R 0)
    (hn : pick i j ∉ Controlled R (Fintype.card ι - 1)) :
    Label F i = Label F j := by
  funext z
  exact (forced_at z.property (fun T _ => ht T) hn).1

theorem between (ht : ∀ T : Test F, raw T ∈ Controlled R 0)
    (hd : Label F i ≠ Label F j) : pick i j ∈ Controlled R (Fintype.card ι - 1) :=
  of_not_not fun hn => hd (forced_label ht hn)

#print axioms forced_at
#print axioms forced_label
#print axioms between

end Accuracy

end ADM.Slice
