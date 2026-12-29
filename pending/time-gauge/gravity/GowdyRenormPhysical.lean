import GowdyRenormForm

/-! # Identification with the exact momentum p = t q′ of an unscaled mode -/
noncomputable section
namespace ADM.Gowdy.Renorm
open Real
open UV (Step scaled y v launch)
set_option maxHeartbeats 750000

variable {k s t : ℝ}

def physicalEnergy (m : Mode k) (t : ℝ) := (m.p t)^2/(2*t) + k^2*t*(m.q t)^2/2

theorem mode_energy (m : Mode k) (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) :
    (raw k s t).eval (√k * y m s) (√k * v m s) = physicalEnergy m t := by
  obtain ⟨h₁,h₂⟩ := UV.scaled_action hk hs ht m
  have hx : (scaled k s t).top (√k * y m s) (√k * v m s) = √k * y m t := by
    rw [h₁,Step.top,Step.top]
    ring
  have hr : (scaled k s t).bot (√k * y m s) (√k * v m s) = √k * v m t := by
    rw [h₂,Step.bot,Step.bot]
    ring
  have e : √k * v m t - √k * y m t / (2*k*t) = m.p t/(√k * √t) := by
    unfold v UV.momentum y
    field_simp
    rw [Real.sq_sqrt ht.le,Real.sq_sqrt hk.le]
    ring
  rw [raw_eval,hx,hr,e,physicalEnergy,y,div_pow,mul_pow,mul_pow,mul_pow,
    Real.sq_sqrt ht.le,Real.sq_sqrt hk.le]
  field_simp

theorem raw_launch (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) (Q P : ℝ) :
    (raw k s t).eval Q P = physicalEnergy (launch k s (Q/√k) (P/√k)) t := by
  have e := mode_energy (launch k s (Q/√k) (P/√k)) hk hs ht
  rw [(UV.launch_data hk hs _ _).1,(UV.launch_data hk hs _ _).2,
    mul_div_cancel₀ _ (Real.sqrt_pos.2 hk).ne',mul_div_cancel₀ _ (Real.sqrt_pos.2 hk).ne'] at e
  exact e

#print axioms mode_energy
#print axioms raw_launch
end ADM.Gowdy.Renorm
