import GowdyVolumeEscapeTail

/-! # A quantile constraint on a moving momentum scale -/
noncomputable section
namespace ADM.Gowdy.VolumeEscape
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace
open ArealFourier (fourier)
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x z w : Kin E} {R c : ℝ} {a b l r t D : ℝ}
open VolumeCurrent
variable (A : Model E)

omit [CompleteSpace E] in
theorem tail_antitone (x : Kin E) : Antitone (fun R : ℝ => ‖x - cut R x‖) := by
  intro R S hrs
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub x (cut S x),Lp.coeFn_sub x (cut R x),
    cut_ae R x, cut_ae S x] with k hk hl hm hn
  rw [hk,hl,Pi.sub_apply,Pi.sub_apply,hm,hn]
  by_cases h : k ∈ Icc (-S) S
  · rw [indicator_of_mem h,sub_self,norm_zero]
    exact norm_nonneg _
  have he : k ∉ Icc (-R) R := fun he => h (Icc_subset_Icc (neg_le_neg hrs) hrs he)
  rw [indicator_of_notMem h,indicator_of_notMem he]

theorem scaled_tail {s d : ℝ} (hab : a < b) (hlr : l ≤ r) (hD : 0 < D)
    (hs : 0 < s) (hc : Floor A a b (s^2*D)) (hd : 0 ≤ d) (hx : ‖x‖ ≤ 1) :
    below A x b r - below A x a l ≤
      4 * ‖x - cut (d*s) x‖ + (r-l)*d^2 / ((b-a)*D) := by
  apply (tail_residence A hab hlr (by positivity) hc (mul_nonneg hd hs.le) hx).trans_eq
  congr 1
  have hba := sub_pos.mpr hab
  field_simp

theorem small_fraction {ε : ℝ} (hε : 0 < ε) (a b l r D : ℝ) :
    ∃ d : ℝ, 0 < d ∧ (r-l)*d^2 / ((b-a)*D) < ε := by
  have ht : Continuous (fun d : ℝ => (r-l)*d^2 / ((b-a)*D)) := by fun_prop
  have hz := ht.continuousAt (x := 0)
  have hh : ∀ᶠ d in 𝓝[>] (0:ℝ), (r-l)*d^2 / ((b-a)*D) < ε :=
    (hz.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simpa using hε))
  exact (eventually_mem_nhdsWithin.and hh).exists

theorem scaled_obstruction {ε : ℝ} (hab : a < b) (hlr : l ≤ r) (hD : 0 < D)
    (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ (s : ℝ), 0 < s → Floor A a b (s^2*D) →
      ∀ (x : Kin E), ‖x‖ ≤ 1 → ε ≤ below A x b r - below A x a l →
        ε/8 ≤ ‖x-cut (d*s) x‖ := by
  obtain ⟨d,hd,hh⟩ := small_fraction (half_pos hε) a b l r D
  refine ⟨d,hd,fun s hs hc x hx ht => ?_⟩
  linarith only [scaled_tail A hab hlr hD hs hc hd.le hx,ht,hh]

#print axioms tail_antitone
#print axioms scaled_tail
#print axioms small_fraction
#print axioms scaled_obstruction

end ADM.Gowdy.VolumeEscape
