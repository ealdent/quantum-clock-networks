import RetardedProperRecover

/-! # Complete identification through the first metric order -/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000


open Filter
open scoped Topology

def linearMoment (u : Interaction) (z : Q) (f k : R) : ℝ :=
  linearCoefficient u * avg (f*k*phi z)

/-- Indistinguishable to the first spatial order along the specified
large-volume curves, with every smooth pair of scalar probes. -/
def Agree (u : Interaction) (Λ : ℝ) (z y : Q) : Prop :=
  ∀ f k, Tendsto (fun t => Real.exp (4/3*t) *
    ((proper u Λ (path z t) f k).re - (proper u Λ (path y t) f k).re)) atTop (𝓝 0)

private theorem downscale {a : ℝ → ℝ} {b : ℝ}
    (h : Tendsto (fun t => Real.exp (4/3*t) * a t) atTop (𝓝 b)) :
    Tendsto (fun t => Real.exp t * a t) atTop (𝓝 0) := by
  have l := (decay (show (-1:ℝ)/3 < 0 by norm_num)).mul h
  rw [zero_mul] at l
  apply l.congr
  intro t
  rw [← mul_assoc,← Real.exp_add,show (-1:ℝ)/3*t + 4/3*t = t by ring]

theorem linear_limit (u : Interaction) (Λ : ℝ) (z : Q) (f k : R) :
    Tendsto (fun t => Real.exp t * ((proper u Λ (path z t) f k).re -
      frequencySq (Half.effective u Λ) * avg (f*k))) atTop
      (𝓝 (linearMoment (Half.effective u Λ) z f k)) := by
  have h := (downscale (correction_limit u Λ z f k)).add_const
    (linearMoment (Half.effective u Λ) z f k)
  rw [zero_add] at h
  apply h.congr
  intro t
  rw [mul_sub,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul,linearMoment]
  ring

variable {u : Interaction} {Λ : ℝ} {z y : Q}

theorem Agree.linear (h : Agree u Λ z y) (f k : R) :
    linearMoment (Half.effective u Λ) z f k = linearMoment (Half.effective u Λ) y f k := by
  have l := (linear_limit u Λ z f k).sub (linear_limit u Λ y f k)
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique l ((downscale (h f k)).congr ?_)
  intro t
  ring

theorem Agree.metric (h : Agree u Λ z y) : (g z).q = (g y).q := by
  apply correction_detects
  intro f k
  have l := (correction_limit u Λ z f k).sub (correction_limit u Λ y f k)
  have e := h.linear f k
  unfold linearMoment at e
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique l ((h f k).congr ?_)
  intro t
  rw [e]
  ring

theorem Agree.scalar (h : Agree u Λ z y) (he : linearCoefficient (Half.effective u Λ) ≠ 0) :
    phi z = phi y := by
  apply detect_field
  intro f
  have hl := h.linear f 1
  rw [linearMoment,linearMoment,mul_one] at hl
  exact mul_left_cancel₀ he hl

theorem identify_linear (h : Agree u Λ z y)
    (he : linearCoefficient (Half.effective u Λ) ≠ 0) : z = y := by
  apply Subtype.ext
  rw [← data_eq z,← data_eq y,h.metric,h.scalar he]

theorem agree_iff : Agree u Λ z y ↔
    (g z).q = (g y).q ∧ (linearCoefficient (Half.effective u Λ) = 0 ∨ phi z = phi y) := by
  constructor
  · intro h
    exact ⟨h.metric,or_iff_not_imp_left.mpr h.scalar⟩
  rintro ⟨hq,hs⟩ f k
  have e : fixed z 0 = fixed y 0 := by
    apply Subtype.ext
    change pack ((g z).q,(0:R)) = pack ((g y).q,(0:R))
    rw [hq]
  have hc : correction z f k = correction y f k := by
    rw [← geometric_zero,← geometric_zero,e]
  have hl : linearMoment (Half.effective u Λ) z f k = linearMoment (Half.effective u Λ) y f k := by
    unfold linearMoment
    rcases hs with h|h
    · rw [h,zero_mul,zero_mul]
    · rw [h]
  unfold linearMoment at hl
  have l := (correction_limit u Λ z f k).sub (correction_limit u Λ y f k)
  rw [hc,sub_self] at l
  apply l.congr
  intro t
  rw [hl]
  ring

#print axioms linear_limit
#print axioms Agree.metric
#print axioms identify_linear
#print axioms agree_iff
end ADM.Quantum.Retarded
