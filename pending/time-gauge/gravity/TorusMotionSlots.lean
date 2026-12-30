import TorusMotionAbsorbBase
import TorusMotionNorm
import TorusStaticMass
import TorusAtlasProjectUnits

/-! # Reading individual standing TT pairs from the absorbed wave energy -/
noncomputable section
namespace ADM.Quantum.Motion
open TorusSpace Wheeler
open TorusAtlas (Atlas Ball frame modeUnit tone_coeff mode_index)
open TorusAtlas.Clip (Window domain domain_iff)
open LatticeAtlas (atomTT atom_pack envelope envelope_pos coefficient)
open TensorForm (Index K_pos K_ge_one)
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 880000

variable {s c a K : ℝ} {u : Atlas s c} {d : TorusAtlas.State}

theorem slot_M (i : Index) : M (atomTT i) = 1 := by
  rw [M,← LatticeLift.field_pair,atom_pack,TensorForm.basis.1,Real.sqrt_one]

theorem slot_G (i : Index) : G (atomTT i) = TensorForm.K i := by
  have h := (Osgood.modalSlope_hasSum (modeUnit i)).tsum_eq
  rw [tsum_eq_single i] at h
  · rw [G,TorusStaticCurv.energy_pair,← TorusAtlas.Project.frame_wave,← h]
    change sqrt ((TensorForm.K i * coefficient (TorusAtlas.tone (LatticeAtlas.site i) i.2.2) i)^2)
      = TensorForm.K i
    rw [tone_coeff,mode_index,if_pos rfl,mul_one,Real.sqrt_sq (K_pos i).le]
  · intro j hj
    change (TensorForm.K j * coefficient (TorusAtlas.tone (LatticeAtlas.site i) i.2.2) j)^2 = 0
    rw [tone_coeff,mode_index,if_neg hj,mul_zero,zero_pow (by decide : 2 ≠ 0)]

theorem waveP_slot (hd : Ball s u.t d) (i : Index) :
    avg (pair (atomTT i) (waveP u d)) = exp (-(2*d.1)) * coefficient d.2.2.2 i := by
  rw [waveP,pair_sub,map_sub,(TorusAtlas.Complementary.actual_reads hd).2,
    (TorusAtlas.Complementary.actual_reads (low_ball hd)).2]
  simp [low,coefficient]

/-- The same constant works at every frequency before division by the
analytic envelope. The momentum bound uses the dual first-order norm. -/
theorem Absorbed.slot (hb : Absorbed u d K) (hd : Ball s u.t d) (i : Index) :
    |TensorForm.K i * coefficient d.2.1.2 i| ≤ K * sqrt (excess u d) ∧
    |exp (-(2*d.1)) * coefficient d.2.2.2 i| ≤
      K * (1 + TensorForm.K i) * sqrt (excess u d) := by
  constructor
  · refine le_trans ?_ hb.gradient
    apply le_of_sq_le_sq _ (G_nonneg _)
    rw [sq_abs,G_sq,TorusStaticCurv.energy_pair,waveQ]
    have h := Osgood.modalSlope_hasSum (high d.2.1)
    exact (h.summable.le_tsum i (fun _ _ => sq_nonneg _)).trans_eq h.tsum_eq
  · rw [← waveP_slot hd]
    simpa only [H1,slot_M,slot_G] using hb.weak (atomTT i)

private theorem unweight {b v t B D E : ℝ} (hb : 0 < b) (ht : 0 < t)
    (hD : 0 ≤ D) (hE : 0 ≤ E)
    (h : |t * (b*v)| ≤ B * sqrt E) (hd : 1 ≤ D*t) :
    v^2 ≤ (D*B/b)^2 * E := by
  have hv : |v| ≤ D*B/b * sqrt E := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hb]
    calc
      _ ≤ D*t * (|v| * b) := le_mul_of_one_le_left (by positivity) hd
      _ = D * |t * (b*v)| := by rw [abs_mul,abs_mul,abs_of_pos ht,abs_of_pos hb]; ring
      _ ≤ D * (B * sqrt E) := mul_le_mul_of_nonneg_left h hD
      _ = _ := by ring
  simpa only [sq_abs,mul_pow,Real.sq_sqrt hE] using pow_le_pow_left₀ (abs_nonneg _) hv 2

/-- No spatial truncation is used. Only the elapsed logarithmic scale in
the common window enters the momentum conversion factor. -/
theorem slot_bounds (w : Window u a) (hk : 0 < K)
    (hb : ∀ d ∈ domain s a, Absorbed u d K) :
    ∀ i : Index, ∃ C ≥ (0:ℝ), ∀ d ∈ domain s a,
      (d.2.1.2 i)^2 ≤ C * excess u d ∧ (d.2.2.2 i)^2 ≤ C * excess u d := by
  intro i
  let B := K * (1+TensorForm.K i)
  let D := exp (2*(s+a))
  refine ⟨max ((1*K/envelope i)^2) ((D*B/envelope i)^2),
    (sq_pos_of_pos (div_pos (mul_pos one_pos hk) (envelope_pos i))).le.trans (le_max_left _ _),?_⟩
  intro d hd
  have h := hb d hd
  have h₁ := h.slot (w.inside d hd) i
  have hD : 1 ≤ D * exp (-(2*d.1)) := by
    rw [show D = exp (2*(s+a)) from rfl,← Real.exp_add,Real.one_le_exp_iff]
    linarith only [(abs_le.mp (domain_iff.mp hd).1).2]
  exact ⟨(unweight (envelope_pos i) (K_pos i) zero_le_one h.pos
      h₁.1 (by rw [one_mul]; exact K_ge_one i)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) h.pos),
    (unweight (envelope_pos i) (Real.exp_pos _) (Real.exp_pos _).le h.pos h₁.2 hD).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) h.pos)⟩

#print axioms slot_M
#print axioms slot_G
#print axioms waveP_slot
#print axioms Absorbed.slot
#print axioms slot_bounds
end ADM.Quantum.Motion
