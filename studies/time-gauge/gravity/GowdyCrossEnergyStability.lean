import GowdyCrossEnergyStabilityCone
import GowdyCrossControl

/-! # Uniform error propagation on compact time strips

The cone estimate gives an explicit constant independent of the location
of the initial slice. The same estimate applies to zero initial errors and
inhomogeneous sources.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Char
open Set Real
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

variable {l r s t x K D B : ℝ} {u h : Bundle}

theorem stability_point (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) (hK : 0 ≤ K)
    (hD : 0 ≤ D) (hu : OnStrip u l r) (hd : Along u h l r)
    (hb : ∀ i y, |y-x| ≤ |s-t| → |u i (s,y)| ≤ B)
    (hh : ∀ i τ y A, τ ∈ Icc l r → (∀ j, |u j (τ,y)| ≤ A) → |h i (τ,y)| ≤ K*A + D)
    (i : Face) : |u i (t,x)| ≤ exp (K*|t-s|) * (B + D*|t-s|) := by
  have he := uIcc_subset_Icc hs ht
  refine stability_cone (u := u) (h := h) hK hD ?_ ?_ hb ?_ i
  · exact fun a => (hu.cont a).mono (fun _ hp => ⟨he hp.1,mem_univ _⟩)
  · exact fun a p hp => (hd a p.1 p.2 (he hp.1)).mono he
  exact fun a p A hp => hh a p.1 p.2 A (he hp.1)

theorem stability_uniform (hs : s ∈ Icc l r) (hK : 0 ≤ K)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hu : OnStrip u l r) (hd : Along u h l r)
    (hb : ∀ i x, |u i (s,x)| ≤ B)
    (hh : ∀ i τ y A, τ ∈ Icc l r → (∀ j, |u j (τ,y)| ≤ A) → |h i (τ,y)| ≤ K*A + D) :
    BoundedBy u l r (exp (K*(r-l)) * (B + D*(r-l))) := by
  intro i t x ht
  have he : |t-s| ≤ r-l := abs_le.mpr
    ⟨by linarith [ht.1,hs.2],by linarith [ht.2,hs.1]⟩
  refine (stability_point (x := x) hs ht hK hD hu hd (fun a y _ => hb a y) hh i).trans ?_
  exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left he hK))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left he hD)) (by positivity) (by positivity)

theorem stability : Stability := by
  intro l r K _ hlr hK
  have hΔ : 0 ≤ r-l := sub_nonneg.mpr hlr
  refine ⟨exp (K*(r-l)) * (1+(r-l)),by positivity,?_⟩
  intro s B D u h hs hB hD hu hd hb hh i t x ht
  refine (stability_uniform hs hK hB hD hu hd hb hh i t x ht).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hΔ hB]) (by positivity)

#print axioms stability_point
#print axioms stability_uniform
#print axioms stability
end ADM.Gowdy.Cross.Char
