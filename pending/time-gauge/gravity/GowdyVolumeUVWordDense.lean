import GowdyVolumeUVShearTower
import GowdyProductSlot

/-! # Density of finite products of squeezed rays

Every word has a tail equal to the vacuum ray. One-site density lets us
remove the ray restriction on the finite initial segment, one slot at
a time. Product induction then gives the assertion on the completion.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open Product (Word fill slot slot_apply slot_self)
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

theorem ray_word_induction (P : Radiation → Prop) (hc : IsClosed {x | P x})
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ c : ℂ, ∀ x, P x → P (c • x))
    (hr : ∀ f : Product.Word ground, (∀ n, ∃ z : Labels, f.val n = ray z) → P (Product.ket f))
    (x : Radiation) : P x := by
  have aux (n : ℕ) (f : Word ground) (ht : ∀ i ≥ n, ∃ z : Labels, f.val i = ray z) :
      P (Product.ket f) := by
    induction n generalizing f with
    | zero => exact hr f fun i => ht i (Nat.zero_le _)
    | succ n ih =>
      rw [← slot_self f n]
      refine ray_induction (fun v => P (slot f n v)) (hc.preimage (slot f n).continuous)
        (by simpa only [map_zero] using hz)
        (fun a b p q => by dsimp only; rw [map_add]; exact ha _ _ p q)
        (fun c a p => by dsimp only; rw [map_smul]; exact hs _ _ p) ?_ _
      intro z
      rw [slot_apply]
      apply ih
      intro i hi
      rcases hi.eq_or_lt with he | he
      · subst i
        exact ⟨z,by simp [fill]⟩
      · simpa only [fill,if_neg he.ne'] using ht i he
  refine Product.induction x hc ?_ hz ha hs
  intro f
  obtain ⟨n,hn⟩ := f.property
  exact aux n f fun i hi => ⟨vacLabel,(hn i hi).trans ray_vacLabel.symm⟩

#print axioms ray_word_induction

end ADM.Gowdy.VolumeUV
