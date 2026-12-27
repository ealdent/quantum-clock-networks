import Formal.RingParity

/-!
Uniform separation when no connected cover exists. Compactness is
needed only for one bounded array of aligned amplitudes. The root
central-sector mass is positive in every complete protocol.
-/
noncomputable section
namespace RingUncovered
open RingMissing RingStation RingGraph RingObservation RingTensor RingProduct
open RingCube RingForest RingParity RingLimit RingGap RingAffine

universe u
variable {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {R : RingHaar.Ring E} {X : Links E L} {g : E → Three} {p : Three → E}
    {b : Finset E → ℂ}

def residual (b : Finset E → ℂ) : ℝ := ∑ s, ‖response b s - central b‖^2

theorem residual_pos (b : Finset E → ℂ) : 0 ≤ residual b :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem zero (many : 4 ≤ Fintype.card E) (h : Parity p b) (z : residual b = 0) :
    ‖central b‖^2 ≤ 0 := by
  have f : central b = 0 := by
    apply vanishing many h
    intro s
    have d := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg ‖response b i - central b‖)).mp z s (Finset.mem_univ _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp d))
  simp [f]

theorem compact (p : Three → E) :
    IsCompact {b : Finset E → ℂ | ‖b‖ ≤ 1 ∧ Parity p b} := by
  have ball : {b : Finset E → ℂ | ‖b‖ ≤ 1} = Metric.closedBall 0 1 := by
    ext b
    simp [Metric.mem_closedBall]
  have cl : IsClosed {b : Finset E → ℂ | Parity p b} := by
    unfold Parity
    rw [Set.setOf_forall]
    exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  exact (show IsCompact {b : Finset E → ℂ | ‖b‖ ≤ 1} by rw [ball]; exact isCompact_closedBall _ _
    ).inter_right cl

theorem continuous_residual : Continuous (residual (E := E)) := by
  have resp (s : Finset E) : Continuous (fun b => response b s) := by
    simp only [response,central]
    split <;> fun_prop
  unfold residual central
  exact continuous_finset_sum _ fun s _ => ((resp s).sub (by fun_prop)).norm.pow 2

def multiplier (E : Type) [Fintype E] [DecidableEq E] :=
  (Fintype.card (Finset E) : ℝ) * (Fintype.card E : ℝ)^2

theorem estimate (U : Report E) (d : E) :
    residual (align b U d) ≤ multiplier E * energy b U := by
  calc
    _ ≤ ∑ _s : Finset E, (Fintype.card E : ℝ)^2 * energy b U := by
      apply Finset.sum_le_sum
      intro s _
      rw [response_align,center_align]
      exact calibrated_distance b U d s
    _ = _ := by rw [multiplier,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

theorem leaf_bound (many : 4 ≤ Fintype.card E) (w : Blind R X p g) (d : E)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Rows E (Input L)) (U : Report E),
      (∀ i, RingGram.BlockOK (RingObservation.rank v i)) →
      ‖central (signal (basis R X) v)‖^2 ≤ ε + C * energy (signal (basis R X) v) U := by
  have cont : Continuous (fun b : Finset E → ℂ => ‖central b‖^2) := by unfold central; fun_prop
  obtain ⟨K,hk,f⟩ := penalty (compact p) cont continuous_residual (fun a _ => residual_pos a)
    (fun _ ha => zero many ha.2) ep
  have pos : 0 ≤ multiplier E := by unfold multiplier; positivity
  refine ⟨K * multiplier E + 1,by positivity,?_⟩
  intro v U h
  let a := signal (basis R X) v
  have norm : ‖align a U d‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro s
    rw [align,norm_mul,gauge_norm,one_mul]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mp (signal_bound _ h) s
  have q := f _ ⟨norm,aligned w v U d⟩
  rw [center_align] at q
  apply q.trans
  rw [add_mul,one_mul,mul_assoc]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (estimate _ _) hk).trans
    (le_add_of_nonneg_right (energy_nonneg _ _)))

theorem uncovered_gap [Nonempty E] (many : 4 ≤ Fintype.card E)
    (none : ¬ ∃ C, Covers R C ∧ Connected X C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {V : Type u} {T : History V}
      {H : V → States E (Input L)} {s : V → ℝ} {o : V},
      Trial (basis R X) R T H s o → s o ≤ RingScore.optimum (Fintype.card E) - δ := by
  obtain ⟨p,g,w⟩ := witness none
  have r := (base_ok E (Input L)).1
  obtain ⟨C,hc,bound⟩ := leaf_bound many w (Classical.arbitrary E) (half_pos r)
  have hs : 0 < coeffScore E (Input L) := mul_pos (by norm_num)
    (RingScore.scale_pos (Fintype.card_pos (α := E)) r)
  refine ⟨base E (Input L) / 2 / (C * coeffScore E (Input L)),by positivity,?_⟩
  intro V T H s o h
  have b := T.compare (h.process.fair _ (sector_separate (basis R X) ∅))
    (T.add (T.constant (base E (Input L) / 2)) (T.mul C h.fair_loss))
    (by
      intro i hi
      obtain ⟨v,U,hv,hl⟩ := h.loss_last i hi
      have ok := h.process.ok i
      rw [hv] at ok
      rw [hv,sector_pure,hl]
      simpa only [response,true_or,if_true] using bound v U ok) o
  rw [h.initial,sector_ref,h.loss_root (by omega),← mul_assoc] at b
  apply le_sub_comm.mp
  rw [div_le_iff₀ (mul_pos hc hs),mul_comm]
  linarith

end RingUncovered
