import GowdyUVPair

/-!
# The ultraviolet dichotomy

Square summability holds at every pair of positive times after the
canonical change to (y,y′). Every fixed reference ρ > 0 in the original
(q,p) variables fails at distinct positive times.
-/

noncomputable section
namespace ADM.Gowdy.UV
open Real Filter
open scoped Topology
set_option maxHeartbeats 750000

variable {ρ s t : ℝ}

theorem Square.tends_zero {M : ℝ → Step} (h : Square M) :
    Tendsto (fun n => ‖(M (freq n)).beta‖) atTop (𝓝 0) := by
  unfold Square at h
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h.tendsto_atTop_zero.sqrt

theorem Square.double_tends_zero {M : ℝ → Step} (h : Square M) :
    Tendsto (fun n => ‖(M (2*freq n)).beta‖) atTop (𝓝 0) := by
  have hu : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (by intro n; dsimp; omega) tendsto_id
  refine (h.tends_zero.comp hu).congr' (Eventually.of_forall fun n => ?_)
  have e : freq (2*n+1) = 2 * freq n := by unfold freq; push_cast; ring
  simp only [Function.comp_apply,e]

theorem raw_lower_eventually (ρ : ℝ) (hs : 0 < s) (hst : s < t) :
    ∀ᶠ n in atTop, |s-t| / (8*√s*√t) ≤
      ‖(raw ρ (freq n) s t).beta‖ + ‖(raw ρ (2*freq n) s t).beta‖ := by
  have h : 0 < |s-t| := abs_pos.mpr (sub_ne_zero.mpr hst.ne)
  filter_upwards [freq_tendsto.eventually (eventually_ge_atTop (6*cost s t / |s-t|))] with n hn
  exact pair_lower ρ (freq_ge n) hs hst.le
    ((div_le_iff₀ h).mp hn |>.trans_eq (mul_comm _ _))

theorem raw_diverges_forward (ρ : ℝ) (hs : 0 < s) (hst : s < t) :
    ¬ Square (fun k => raw ρ k s t) := by
  intro h
  have e := ge_of_tendsto (h.tends_zero.add h.double_tends_zero) (raw_lower_eventually ρ hs hst)
  have ht := hs.trans hst
  have hp : 0 < |s-t| := abs_pos.mpr (sub_ne_zero.mpr hst.ne)
  rw [zero_add] at e
  exact (by positivity : 0 < |s-t|/(8*√s*√t)).not_ge e

theorem raw_square_iff (hρ : 0 < ρ) (hs : 0 < s) (ht : 0 < t) :
    Square (fun k => raw ρ k s t) ↔ s = t := by
  constructor
  · intro h
    rcases lt_trichotomy s t with hst|hst|hts
    · exact (raw_diverges_forward ρ hs hst h).elim
    · exact hst
    · apply (raw_diverges_forward ρ ht hts).elim
      unfold Square at h ⊢
      refine h.congr fun n => ?_
      dsimp only
      rw [raw_reverse hρ (freq_pos n) hs ht, Step.adj_beta_sq]
  · rintro rfl
    unfold Square
    simpa only [raw_identity ρ (freq_pos _) hs, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] using (summable_zero : Summable (fun _ : ℕ => (0 : ℝ)))

theorem dichotomy (hρ : 0 < ρ) (hs : 0 < s) (ht : 0 < t) (hne : s ≠ t) :
    Square (fun k => scaled k s t) ∧ ¬ Square (fun k => raw ρ k s t) :=
  ⟨scaled_square hs ht, (raw_square_iff hρ hs ht).not.mpr hne⟩

#print axioms Square.tends_zero
#print axioms Square.double_tends_zero
#print axioms raw_lower_eventually
#print axioms raw_diverges_forward
#print axioms raw_square_iff
#print axioms dichotomy

end ADM.Gowdy.UV
