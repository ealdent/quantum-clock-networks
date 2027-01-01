import ModularTime.AreaPowerCurve
import ModularTime.AreaTwoPoint

/-! From heterogeneous relative calibration intervals to a single
affine risk certificate. The common gain is optimized separately for
each candidate separation. -/
noncomputable section
namespace ModularTime.Gowdy.Shared
open Real Cov Set Finset
set_option maxHeartbeats 1100000

structure Chord (H : ℝ) where
  x : ℝ
  d : ℝ
  c : ℝ
  hx : 0 ≤ x
  hd : 0 ≤ d
  hi : x+d ≤ H

variable {I : Type*} [Fintype I] {w u h : I → ℝ} {H t d E r : ℝ}

def drift (u : I → ℝ) (x d : ℝ) (i : I) := logRate (u i) (x+d) - logRate (u i) x
def charge (w u h : I → ℝ) (s : Chord H) := bill w (drift u s.x s.d) h s.c
def half (s : Chord H) := (s.d/2)^2

theorem Chord.limit (s : Chord H) : s.d ≤ H := by linarith only [s.hx,s.hi]

omit [Fintype I] in
theorem chord_compare (hu : ∀ i, 0 < u i) (s p : Chord H)
    (ht : t ∈ Icc (0:ℝ) 1) (hd : 0 < d) (hD : d ≤ H)
    (he : d^2 = (1-t)*s.d^2+t*p.d^2) :
    let a := (1-t)*s.d/d
    let b := t*p.d/d
    let X := drift u s.x s.d
    let Y := drift u p.x p.d
    let Z := drift u (H-d) d
    ∀ i j, |Z i-Z j| ≤ |(a*X i+b*Y i)-(a*X j+b*Y j)| := by
  intro a b X Y Z
  obtain ⟨ha,hb,hc,hz⟩ := rms_weights ht s.hd p.hd hd he
  have hs (i j : I) (hij : u i ≤ u j) :
      |Z i-Z j| ≤ |(a*X i+b*Y i)-(a*X j+b*Y j)| := by
    have h1 := end_mix (hu i) hij ⟨s.hd,s.limit⟩ ⟨p.hd,p.limit⟩ ha hb hc
    rw [hz] at h1
    have h2 := end_min (hu i) hij s.hd s.hx s.hi
    have h3 := end_min (hu i) hij p.hd p.hx p.hi
    have hp := contrast_mono (hu i) hij (sub_nonneg.mpr hD) (sub_le_self H hd.le)
    have h4 := h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2 ha)
      (mul_le_mul_of_nonneg_left h3 hb))
    unfold X Y Z drift
    rw [sub_add_cancel]
    unfold lastDiff contrast at h4
    unfold contrast at hp
    rw [abs_of_nonneg (by linarith only [hp] :
      0 ≤ (logRate (u i) H-logRate (u i) (H-d))-(logRate (u j) H-logRate (u j) (H-d)))]
    unfold a b
    exact le_trans (by linarith only [h4]) (le_abs_self _)
  intro i j
  rcases le_total (u i) (u j) with h|h
  · exact hs i j h
  · rw [abs_sub_comm,abs_sub_comm (a*X i+b*Y i)]
    exact hs j i h

theorem chord_rms [Nonempty I] (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 < u i)
    (hh : ∀ i, 0 ≤ h i) (s p : Chord H) (ht : t ∈ Icc (0:ℝ) 1)
    (hd : 0 < d) (he : d^2 = (1-t)*s.d^2+t*p.d^2) :
    ∃ q : Chord H, q.d = d ∧ q.x = H-d ∧ charge w u h q ≤
      (1-t)*charge w u h s + t*charge w u h p := by
  have hD : d ≤ H := by
    have h0 := s.hd.trans s.limit
    apply le_of_sq_le_sq _ h0
    linarith only [he,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s.hd s.limit 2)
      (sub_nonneg.mpr ht.2),mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.hd p.limit 2) ht.1]
  obtain ⟨c,hc⟩ := mix_center hw hh ht s.hd p.hd hd he _ _ _ s.c p.c
    (chord_compare hu s p ht hd hD he)
  exact ⟨⟨H-d,d,c,sub_nonneg.mpr hD,hd.le,(sub_add_cancel H d).le⟩,rfl,rfl,hc⟩

theorem power_line [Nonempty I] (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 < u i)
    (hh : ∀ i, 0 ≤ h i) (hH : 0 ≤ H) (hE : 0 < E) (hr : 0 ≤ r)
    (hmax : ∀ q : Chord H, q.x = H-q.d → charge w u h q ≤ E → half q ≤ r) :
    ∃ b, Majorant (charge w u h : Chord H → ℝ) half E r b := by
  have h0 : ∃ s : Chord H, charge w u h s = 0 := by
    refine ⟨⟨0,0,0,le_rfl,le_rfl,by simpa⟩,?_⟩
    have hz (i : I) : box 0 (h i) = 0 := by
      unfold box
      exact max_eq_right (by linarith only [hh i])
    simp [charge,bill,drift,hz,toll]
  apply (two_iff (loss:=half) hE (fun q => sq_nonneg _) h0).mp
  intro s p t ht hc
  let d := √((1-t)*s.d^2+t*p.d^2)
  have hpos : 0 ≤ d := Real.sqrt_nonneg _
  have he : d^2 = (1-t)*s.d^2+t*p.d^2 :=
    Real.sq_sqrt (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _))
      (mul_nonneg ht.1 (sq_nonneg _)))
  unfold half
  rcases hpos.eq_or_lt with h0|hd
  · rw [← h0] at he
    linarith only [he,hr]
  obtain ⟨q,hq,hx,hc'⟩ := chord_rms hw hu hh s p ht hd he
  have hh' := hmax q (by rw [hq]; exact hx) (hc'.trans hc)
  rw [half,hq] at hh'
  linarith only [he,hh']

end ModularTime.Gowdy.Shared
