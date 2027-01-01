import GowdyVolumeDetectPhase
import GowdyVolumeTightNarrow

/-! # Uniform translation test on an annulus of signed momenta

A fixed annulus retains at least half of the norm eventually, without
identifying the changing Hilbert fibres. The same translation gives a
positive linear detection constant throughout a bounded action range. -/

noncomputable section
namespace ADM.Gowdy.VolumeDetect
open Filter History MeasureTheory Set VolumeTrace VolumeFlow VolumeEscape
open VolumeSubtract (run run_ae)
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

private theorem point_bound {C : ℝ} (hdr : d ≤ R)
    (hg : ∀ k : ℝ, d ≤ |k| → |k| ≤ R →
      C ≤ ‖phase (-t/k) - phase (-t/(k+p))‖) (x : Kin E) :
    ∀ᵐ k : ℝ, C * ‖(cut R x - cut d x) k‖ ≤
      ‖(run t x) k - phase (-t/(k+p)) • x k‖ := by
  filter_upwards [cut_ae R x,cut_ae d x,Lp.coeFn_sub (cut R x) (cut d x),
    run_ae t x] with k hR hd hs ht
  rw [hs,Pi.sub_apply,hR,hd,ht,← sub_smul,norm_smul]
  by_cases hk : k ∈ Icc (-R) R
  · rw [indicator_of_mem hk]
    by_cases ha : k ∈ Icc (-d) d
    · rw [indicator_of_mem ha,sub_self,norm_zero,mul_zero]
      positivity
    rw [indicator_of_notMem ha,sub_zero]
    exact mul_le_mul_of_nonneg_right
      (hg k (le_of_not_ge (fun h => ha (abs_le.mp h))) (abs_le.mpr hk)) (norm_nonneg _)
  have ha : k ∉ Icc (-d) d := fun h => hk (Icc_subset_Icc (neg_le_neg hdr) hdr h)
  rw [indicator_of_notMem hk,indicator_of_notMem ha,sub_zero,norm_zero,mul_zero]
  positivity

theorem annulus_bound {C : ℝ} (hC : 0 ≤ C) (hdr : d ≤ R)
    (hg : ∀ k : ℝ, d ≤ |k| → |k| ≤ R →
      C ≤ ‖phase (-t/k) - phase (-t/(k+p))‖) (x : Kin E) :
    C * ‖cut R x - cut d x‖ ≤ ‖shift p (run t x) - run t (shift p x)‖ := by
  let y := cut R x - cut d x
  have he : C * ‖y‖ = ‖C • shift p y‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hC,LinearIsometryEquiv.norm_map]
  rw [he]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_smul C (shift p y),Lp.coeFn_sub (shift p (run t x)) (run t (shift p x)),
    shift_ae p y,shift_ae p (run t x),shift_ae p x,run_ae t (shift p x),
    (measurePreserving_sub_right volume p).quasiMeasurePreserving.ae (point_bound hdr hg x)]
    with k h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hC,h₃,h₂,Pi.sub_apply,
    h₄,h₆,h₅]
  rw [sub_add_cancel] at h₇
  exact h₇

end One

section Family

variable {ι : Type*} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  {u : Filter ι} {X : ∀ i, Kin (E i)} {s t : ι → ℝ} {M : ℝ}

theorem annulus (hn : ∀ᶠ i in u, ‖X i‖ = 1)
    (hp : TightPosition u X) (hk : ScaleTight u X) :
    ∃ d R : ℝ, 0 < d ∧ d ≤ R ∧ ∀ᶠ i in u, 1/2 ≤ ‖cut R (X i) - cut d (X i)‖ := by
  obtain ⟨d,hd,hl⟩ := hp.near_zero (hn.mono (fun _ h => h.le))
    (by norm_num : (0:ℝ) < 1/4)
  obtain ⟨R,_,hr⟩ := hk (1/4) (by norm_num)
  refine ⟨d,max d R,hd,le_max_left _ _,?_⟩
  filter_upwards [hn,hl,hr] with i hi h₁ h₂
  have h₃ : ‖X i - cut (max d R) (X i)‖ ≤ ‖X i - cut R (X i)‖ :=
    tail_antitone (X i) (le_max_right _ _)
  have h₄ := norm_sub_norm_le (X i) (cut (max d R) (X i))
  have h₅ := norm_sub_norm_le (cut (max d R) (X i)) (cut d (X i))
  linarith only [hi,h₁,h₂,h₃,h₄,h₅]

theorem uniform (hM : 0 < M) (hn : ∀ᶠ i in u, ‖X i‖ = 1)
    (hp : TightPosition u X) (hk : ScaleTight u X) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧ ∀ᶠ i in u, ∀ t : ℝ, |t| ≤ M →
      C * |t| ≤ ‖shift p (run t (X i)) - run t (shift p (X i))‖ := by
  obtain ⟨d,R,hd,hR,ha⟩ := annulus hn hp hk
  obtain ⟨p,C,hp',hC,hg⟩ := translation hd (hd.trans_le hR) hM
  refine ⟨p,C/2,hp',half_pos hC,?_⟩
  filter_upwards [ha] with i hi t ht
  have he : C/2 * |t| = C * |t| * (1/2) := by ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans
    (annulus_bound (by positivity) hR (hg t ht) (X i))

theorem detect {t : ℝ} (ht : t ≠ 0) (hn : ∀ᶠ i in u, ‖X i‖ = 1)
    (hp : TightPosition u X) (hk : ScaleTight u X) :
    ∃ p d : ℝ, 0 < d ∧ ∀ᶠ i in u,
      d ≤ ‖shift p (run t (X i)) - run t (shift p (X i))‖ := by
  obtain ⟨p,C,_,hC,hg⟩ := uniform (abs_pos.mpr ht) hn hp hk
  exact ⟨p,C * |t|,mul_pos hC (abs_pos.mpr ht),hg.mono fun _ h => h t le_rfl⟩

end Family

#print axioms annulus_bound
#print axioms annulus
#print axioms uniform
#print axioms detect

end ADM.Gowdy.VolumeDetect
