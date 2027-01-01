import GowdyVolumeCausalTransmit

/-! # The exact speed bound holds on every nontrivial radiation model -/
noncomputable section
namespace ADM.Gowdy.VolumeCausal
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCrossing
open VolumeChart VolumeCurrent VolumeUnitary ArealWindow
open scoped InnerProductSpace ENNReal
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F) {a b c d : ℝ}

open VolumeSequence VolumeRotor

theorem sharp [Nontrivial E] (h : b < a + 4/3*(d-c)) {ε : ℝ} (hε : 0 < ε) :
    ∃ X : Data G, ‖X‖ ≤ 1 ∧ left a X.val = X.val ∧
      1-ε < ‖right b (move G c d X).val‖^2 := by
  obtain ⟨v,hv⟩ := exists_ne (0 : E)
  have hu := unitVector_norm hv
  obtain ⟨g,hg,ha,hb⟩ := gap_wave (a := a) (b := b) (c := c) (d := d) (by linarith)
  let L := [above a c,(above b d).neg]
  have ho : event (accepted 0 L) g = g := by
    have hn : event (measurable 0 (above b d).neg) g = g := by
      change event (measurable 0 (above b d)).compl g = _
      rw [event_neg (measurable 0 (above b d)),hb,sub_zero]
    change event ((MeasurableSet.univ.inter (measurable 0 (above b d).neg)).inter
      (measurable 0 (above a c))) g = _
    rw [← event_inter (MeasurableSet.univ.inter (measurable 0 (above b d).neg))
         (measurable 0 (above a c)),ha,
        ← event_inter MeasurableSet.univ (measurable 0 (above b d).neg),hn,event_univ]
  have ht := (fixed_matches A hu).probability (fun _ => hu) L g
  rw [law_apply (accepted 0 L),ho,ENNReal.toReal_ofReal (sq_nonneg _),hg,one_pow] at ht
  obtain ⟨n,hn⟩ := (ht.eventually_const_lt (sub_lt_self 1 hε)).exists
  let x := encode n (unitVector v) g
  have hx : ‖x‖ = 1 := by unfold x;rw [encode_norm,hg,hu,one_mul]
  obtain ⟨hx',hl,hr⟩ := transmit G (x := x) a b c d
  exact ⟨_,hx'.trans_eq hx,hl,by rw [hr];exact hn⟩

theorem no_signal_iff [Nontrivial E] (h : c ≤ d) :
    (∀ X : Data G, left a X.val = X.val → right b (move G c d X).val = 0) ↔
      a + 4/3*(d-c) ≤ b := by
  constructor
  · intro hf
    by_contra! he
    obtain ⟨X,_,hx,ht⟩ := sharp G he (show (0:ℝ)<1 by norm_num)
    rw [hf X hx] at ht
    norm_num at ht
  intro hb X hx
  have hm := (forward G h a X).trans (pow_le_pow_left₀ (norm_nonneg _)
    (event_mono measurableSet_Iic measurableSet_Iic (Iic_subset_Iic.mpr hb) _) 2)
  have hp := partition b (move G c d X).val
  have hn : ‖(move G c d X).val‖ = ‖X.val‖ := (move G c d).norm_map _
  rw [hx] at hm
  rw [hn] at hp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  change ‖X.val‖^2 ≤ ‖left b (move G c d X).val‖^2 at hm
  linarith [sq_nonneg ‖right b (move G c d X).val‖]

#print axioms sharp
#print axioms no_signal_iff

end ADM.Gowdy.VolumeCausal
