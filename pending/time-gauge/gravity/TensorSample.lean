import TensorMargin
import TensorLimit
import ConeRead

/-! # Calibration errors for a one-threshold decision rule -/
noncomputable section
namespace ADM.Cone.Volume.WKB
open Quantum.HJ Quantum.HJ.Flow Read Set MeasureTheory
set_option maxHeartbeats 900000

variable {N : ℕ} {Ψ f : Field} {V δ ρ L T : ℝ} {e : ℚ}

theorem l2_sampling (S : Test) (N : ℕ)
    (hu : MemLp (slice Ψ V) 2 (volume : Measure ℝ)) (hm : 0 < mass (slice Ψ V)) :
    IsProbabilityMeasure (repetitions (slice Ψ V) N) ∧
      S.Sampling Ψ V (repetitions (slice Ψ V) N) (draws N) := by
  letI := WKB.position_probability hu hm
  refine ⟨by unfold repetitions; infer_instance, fun r _ => ⟨?_,?_,?_⟩⟩
  · intro i
    exact measurableSet_lt measurable_const (measurable_pi_apply i)
  · intro i
    have h := joint_probability (ν := Read.position (slice Ψ V)) ({i} : Finset (Fin N)) r
    simpa [repetitions, WKB.position_tail hu hm, above, draws] using h
  · intro i j hij
    have h := joint_probability (ν := Read.position (slice Ψ V)) ({i,j} : Finset (Fin N)) r
    rw [show {ω : Fin N → ℝ | ∀ l ∈ ({i,j} : Finset (Fin N)), (r:ℝ) < ω l} =
      above (draws N) r i ∩ above (draws N) r j by ext ω; simp [above,draws]] at h
    simpa [repetitions, WKB.position_tail hu hm, hij] using h

theorem accurate_transfer {he : 0 < e} {D : (doubled he).Counts N → ℚ}
    (ha : Test.Accurate (T := doubled he) f (Icc 1 T) δ D)
    (h : ∀ V ∈ Icc 1 T, |tail (slice Ψ V) 1 - tail (slice f V) 1| ≤ (e:ℝ)) :
    Test.Accurate (T := single he) Ψ (Icc 1 T) δ D := by
  intro V hV C hC
  apply ha V hV C
  intro r
  have hr : r.val = 1 := Finset.mem_singleton.mp r.property
  have h₁ := abs_le.mp (h V hV)
  have h₂ := hC r
  change |tail (slice Ψ V) (r.val:ℝ) - ((C r).val:ℝ) / (N:ℝ)| ≤ (e:ℝ) at h₂
  change |tail (slice f V) (r.val:ℝ) - ((C r).val:ℝ) / (N:ℝ)| ≤ ((2*e:ℚ):ℝ)
  rw [hr,Rat.cast_one] at h₂ ⊢
  rw [Rat.cast_mul,Rat.cast_ofNat]
  obtain ⟨hl,hu⟩ := abs_le.mp h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem sample_cost (he : 0 < e) (hl : 0 < L) (hd : 0 < δ) (hr : 0 < ρ)
    (he' : L*δ/16 < (e:ℝ)) (hn : 0 < N) (hb : 64 / ((L*δ)^2 * ρ) ≤ (N:ℝ)) :
    (single he).risk N ≤ ρ := by
  apply Test.risk_le _ hr hn
  simp only [single,Finset.card_singleton,Nat.cast_one]
  apply le_trans _ hb
  have hp : 0 < (e:ℝ) := by exact_mod_cast he
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₀ := pow_le_pow_left₀ (show 0 ≤ L*δ / 16 by positivity) he'.le 2
  nlinarith [mul_le_mul_of_nonneg_right h₀ hr.le]

#print axioms l2_sampling
#print axioms accurate_transfer
#print axioms sample_cost
end ADM.Cone.Volume.WKB
