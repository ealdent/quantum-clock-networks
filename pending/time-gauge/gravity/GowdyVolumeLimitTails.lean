import GowdyVolumeLimitProfile

/-! # A single volume window works at all resolutions and all areas on a strip -/
noncomputable section
namespace ADM.Gowdy.VolumeLimit
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set MeasureTheory VolumeSharp VolumePack VolumeFlow
open ArealFourier (fourier)
open scoped ENNReal
variable {D a b c d h ε : ℝ} {f g : Plane → ℝ} {F : ℕ → Plane → ℝ}

theorem complement (c : ℝ) : 1 - seed c = ‖right c (fourier reference)‖^2 := by
  have he := VolumeFlow.partition c (fourier reference)
  have hr : ‖reference‖ = 1 := by rw [reference,X_norm,norm_one]
  rw [LinearIsometryEquiv.norm_map,hr,one_pow] at he
  unfold seed
  linarith only [he]

theorem seed_small (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ seed (-L) + (1-seed L) < ε := by
  have ht := ((left_tail 0 (fourier reference)).pow 2).add
    ((right_tail 0 (fourier reference)).pow 2)
  obtain ⟨t,ht₁,ht₂⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ht.eventually_lt_const (by simpa using hε : (0:ℝ)^2 + 0^2 < ε))).exists
  exact ⟨3/4*t,by positivity,by rw [complement]; simpa only [seed,zero_sub,zero_add] using ht₂⟩

theorem tails (hD : 0 ≤ D) (hh : 0 ≤ h) (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ f, Profile D f →
      f (-h,-L) + (1-f (h,L)) < ε := by
  obtain ⟨L,hL,h₀⟩ := seed_small (half_pos hε)
  let H := 2*h*(3/4+ceiling D h)
  have hp := ceiling_pos hD h
  have hn : 0 ≤ H := by unfold H; positivity
  let w := (H+1)/(ε/2)
  have hw : 0 < w := by unfold w; positivity
  have ht : H/w ≤ ε/2 := by
    rw [div_le_iff₀ hw,show ε/2*w = H+1 from mul_div_cancel₀ _ (by positivity)]
    linarith
  refine ⟨L+w,add_pos hL hw,fun f hf => ?_⟩
  refine (hf.travel hh hw L).trans_lt ?_
  change seed (-L) + (1 - seed L) + H/w < ε
  linarith only [ht,h₀]

#print axioms complement
#print axioms seed_small
#print axioms tails

end ADM.Gowdy.VolumeLimit
