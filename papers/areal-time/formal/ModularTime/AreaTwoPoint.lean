import ModularTime.AreaOrbit

/-! One expected excitation constraint per parameter. Two possible
shared states already test every affine upper bound on the loss.
No topology on the observation set is needed. -/
noncomputable section
namespace ModularTime.Gowdy.Shared
open Finset Set
set_option maxHeartbeats 950000

variable {X : Type*} {cost loss : X → ℝ} {E r a : ℝ}

def Two (cost loss : X → ℝ) (E r : ℝ) : Prop :=
  ∀ x y t, t ∈ Icc (0:ℝ) 1 → (1-t)*cost x + t*cost y ≤ E →
    (1-t)*loss x + t*loss y ≤ r

def Majorant (cost loss : X → ℝ) (E r a : ℝ) : Prop :=
  0 ≤ a ∧ a*E ≤ r ∧ ∀ x, loss x ≤ r + a*(cost x-E)

theorem Majorant.two (h : Majorant cost loss E r a) : Two cost loss E r := by
  intro x y t ht hc
  linarith only [mul_le_mul_of_nonneg_left (h.2.2 x) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (h.2.2 y) ht.1,mul_le_mul_of_nonneg_left hc h.1]

theorem Two.point (h : Two cost loss E r) {x : X} (hx : cost x ≤ E) : loss x ≤ r := by
  simpa using h x x 0 (by simp) (by simpa using hx)

theorem Two.slopes (h : Two cost loss E r) {x y : X}
    (hx : cost x < E) (hy : E < cost y) :
    (loss y-r)/(cost y-E) ≤ (r-loss x)/(E-cost x) := by
  have hp : 0 < cost y - cost x := sub_pos.mpr (hx.trans hy)
  let t := (E-cost x)/(cost y-cost x)
  have he : t*(cost y-cost x) = E-cost x := div_mul_cancel₀ _ hp.ne'
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.le) hp.le,(div_le_one hp).mpr (by linarith)⟩
  have hv := h x y t ht (by linarith only [he])
  rw [div_le_div_iff₀ (sub_pos.mpr hy) (sub_pos.mpr hx)]
  linarith only [mul_le_mul_of_nonneg_right hv hp.le,
    congrArg (fun z => z*loss x) he,congrArg (fun z => z*loss y) he]

theorem two_iff (hE : 0 < E) (hl : ∀ x, 0 ≤ loss x) (hz : ∃ x, cost x = 0) :
    Two cost loss E r ↔ ∃ a, Majorant cost loss E r a := by
  refine ⟨fun h => ?_,fun ⟨_,h⟩ => h.two⟩
  let S : Set ℝ := {s | s = 0 ∨ ∃ y, E < cost y ∧ s = (loss y-r)/(cost y-E)}
  have h0 : (0:ℝ) ∈ S := Or.inl rfl
  have hn : S.Nonempty := ⟨0,h0⟩
  have hu (x : X) (hx : cost x < E) : (r-loss x)/(E-cost x) ∈ upperBounds S := by
    intro s hs
    rcases hs with rfl|⟨y,hy,rfl⟩
    · exact div_nonneg (sub_nonneg.mpr (h.point hx.le)) (sub_nonneg.mpr hx.le)
    exact h.slopes hx hy
  obtain ⟨z,hz⟩ := hz
  have hz' : cost z < E := hz.symm ▸ hE
  have hb : BddAbove S := ⟨_,hu z hz'⟩
  have hlow (x : X) (hx : cost x < E) : sSup S * (E-cost x) ≤ r-loss x :=
    (le_div_iff₀ (sub_pos.mpr hx)).mp (csSup_le hn (hu x hx))
  have haa := hlow z hz'
  rw [hz,sub_zero] at haa
  refine ⟨sSup S,le_csSup hb h0,by linarith only [hl z,haa],fun x => ?_⟩
  rcases lt_trichotomy (cost x) E with hx|hx|hx
  · linarith only [hlow x hx]
  · simpa only [hx,sub_self,mul_zero,add_zero] using h.point hx.le
  have hs : (loss x-r)/(cost x-E) ∈ S := Or.inr ⟨x,hx,rfl⟩
  linarith only [(div_le_iff₀ (sub_pos.mpr hx)).mp (le_csSup hb hs)]

theorem Majorant.average {I : Type*} [Fintype I] (h : Majorant cost loss E r a)
    (w : I → ℝ) (x : I → X) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) {δ : ℝ}
    (hc : ∑ i, w i * cost (x i) ≤ E+δ) :
    ∑ i, w i * loss (x i) ≤ r+a*δ := by
  have hh (i : I) : w i*loss (x i) ≤ w i*(r-a*E) + a*(w i*cost (x i)) :=
    (mul_le_mul_of_nonneg_left (h.2.2 _) (hw i)).trans_eq (by ring)
  apply le_trans (sum_le_sum (fun i _ => hh i))
  rw [sum_add_distrib,← sum_mul,← mul_sum,hs]
  linarith only [mul_le_mul_of_nonneg_left hc h.1]

end ModularTime.Gowdy.Shared
