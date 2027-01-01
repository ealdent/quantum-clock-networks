import GowdyVolumeDetectLawError
import GowdyVolumeTightFamily

/-! # Uniform separation by finitely many position readings

An action of either sign whose magnitude exceeds a fixed tolerance
changes at least one of finitely many half-line probabilities by a
fixed positive amount. Only the two test actions at the tolerance
need to be controlled. Monotonicity extends the result to all larger
actions, including arbitrarily large ones. -/

noncomputable section
namespace ADM.Gowdy.VolumeDetectLaw
open Filter History MeasureTheory Set VolumeTrace VolumeFlow VolumeEscape
open VolumeSubtract (run mass mass_antitone run_zero run_cancel)
open ArealFourier (fourier)
open ArealWindow (event_ae event_inner event_le event_idem)
open VolumeTight (TightPosition)
open Weyl (phase)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

section One

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x : Kin E} {a b t p R M d : ℝ}

theorem between (x : Kin E) (c : ℝ) {s t : ℝ}
    (hs : 0 ≤ s ∧ s ≤ t ∨ t ≤ s ∧ s ≤ 0) :
    |mass c (run s x) - mass c x| ≤ |mass c (run t x) - mass c x| := by
  rcases hs with ⟨h,h'⟩ | ⟨h,h'⟩
  · have ha := VolumeSubtract.mass_le h c x
    have hb : mass c (run t x) ≤ mass c (run s x) := mass_antitone c x h'
    rw [abs_of_nonpos (sub_nonpos.mpr ha),abs_of_nonpos (sub_nonpos.mpr (hb.trans ha))]
    exact neg_le_neg (sub_le_sub_right hb _)
  have ha : mass c x ≤ mass c (run s x) := by
    simpa only [run_zero] using mass_antitone c x h'
  have hb : mass c (run s x) ≤ mass c (run t x) := mass_antitone c x h
  rw [abs_of_nonneg (sub_nonneg.mpr ha),abs_of_nonneg (sub_nonneg.mpr (ha.trans hb))]
  exact sub_le_sub_right hb _

private theorem compare_steps (p t l h : ℝ) (x : Kin E) (hd : 0 ≤ d)
    (n : ℕ) (hm : ∀ c ∈ thresholds l h n, |mass c (run t x) - mass c x| ≤ d^2) :
    ‖shift p (run t x) - run t (shift p x)‖ ≤
      ‖shift p (run t x) - stair p l h n (run t x)‖ + 2*n*d +
        ‖shift p x - stair p l h n x‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (run t (stair p l h n x)) _).trans
    (add_le_add ?_ ?_)
  · exact (norm_sub_le_norm_sub_add_norm_sub _ (stair p l h n (run t x)) _).trans
      (add_le_add le_rfl (stair_gap p t l h x hd n hm))
  rw [← map_sub,LinearIsometryEquiv.norm_map,norm_sub_rev]

end One

section Family

variable {ι : Type*} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  {u : Filter ι} {X : ∀ i, Kin (E i)} {s t : ι → ℝ} {M : ℝ}

theorem finite_thresholds (hn : ∀ᶠ i in u, ‖X i‖ = 1)
    (hp : TightPosition u X) (hk : ScaleTight u X) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : Finset ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in u, ∀ t : ℝ, ε ≤ |t| →
      ∃ c ∈ D, δ ≤ |mass c (run t (X i)) - mass c (X i)| := by
  obtain ⟨p,C,hp',hC,hg⟩ := VolumeDetect.uniform hε hn hp hk
  let ρ := C*ε/8
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨l,r,hw⟩ := hp.uniform (hn.mono (fun _ h => h.le)) ε (show 0 < ρ^2 by positivity)
  let h := ρ/p
  have hh : 0 < h := div_pos hρ hp'
  have hph : |p| * h = ρ := by rw [abs_of_pos hp']; exact mul_div_cancel₀ _ hp'.ne'
  obtain ⟨n,hn'⟩ := exists_nat_gt ((r-l)/h)
  have hr : r ≤ node l h n := by
    unfold node
    linarith only [(div_lt_iff₀ hh).mp hn']
  let d := ρ/(2*n+1)
  have hd : 0 < d := by unfold d; positivity
  have hnd : 2*n*d ≤ ρ := by
    have he : (2*n+1)*d = ρ := mul_div_cancel₀ _ (by positivity)
    linarith only [he,hd]
  refine ⟨thresholds l h n,d^2,by positivity,?_⟩
  filter_upwards [hn,hg,hw] with i hi h₁ h₂ t ht
  obtain ⟨s,hs,hst⟩ : ∃ s : ℝ, |s| = ε ∧ (0 ≤ s ∧ s ≤ t ∨ t ≤ s ∧ s ≤ 0) := by
    rcases le_total 0 t with hpos|hneg
    · rw [abs_of_nonneg hpos] at ht
      exact ⟨ε,abs_of_pos hε,Or.inl ⟨hε.le,ht⟩⟩
    rw [abs_of_nonpos hneg] at ht
    exact ⟨-ε,by rw [abs_neg,abs_of_pos hε],Or.inr ⟨by linarith,neg_nonpos.mpr hε.le⟩⟩
  have ha (a : ℝ) (ha : |a| ≤ ε) :
      ‖shift p (run a (X i)) - stair p l h n (run a (X i))‖ ≤ 3*ρ := by
    obtain ⟨hlo,hhi⟩ := abs_le.mp ha
    have hl' := le_of_sq_le_sq ((h₂ a).1 hlo).le hρ.le
    have hr' := le_of_sq_le_sq ((h₂ a).2 hhi).le hρ.le
    have hr'' : ‖right (node l h n) (fourier (run a (X i)))‖ ≤ ρ :=
      (ArealWindow.event_mono _ _ (Ioi_subset_Ioi hr) _).trans hr'
    refine (stair_error p l hh.le n (run a (X i))).trans ?_
    rw [hph,LinearIsometryEquiv.norm_map,hi,mul_one]
    linarith only [hl',hr'']
  have ha₀ := ha 0 (by rw [abs_zero]; exact hε.le)
  rw [run_zero] at ha₀
  by_contra! hm
  have hs' := h₁ s hs.le
  rw [hs] at hs'
  have hb := compare_steps p s l h (X i) hd.le n (fun c hc =>
    (between (X i) c hst).trans (hm c hc).le)
  have hh' : C*ε = 8*ρ := by unfold ρ; ring
  linarith only [hs',ha₀,ha s hs.le,hb,hnd,hh',hρ]

end Family

#print axioms between
#print axioms finite_thresholds

end ADM.Gowdy.VolumeDetectLaw
