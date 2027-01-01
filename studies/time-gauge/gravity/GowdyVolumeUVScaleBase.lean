import GowdyVolumeUVScaleFourier

/-! # Time-dependent canonical scaling at fixed geometric volume -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Scale
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Real Back Cross.VolumeMovingForm
open scoped Interval
variable {α : Type} [Fintype α]

def s (ν : ℕ) (b : ℝ) := if ν = 0 then (1:ℝ) else √(ν:ℝ) * exp (b/2)
def qNew (ν : ℕ) (b q : ℝ) := s ν b * q
def pNew (ν : ℕ) (b p : ℝ) := p / s ν b

theorem s_pos (ν : ℕ) (b : ℝ) : 0 < s ν b := by
  unfold s
  split
  · exact one_pos
  positivity

theorem s_sq {ν : ℕ} (h : ν ≠ 0) (b : ℝ) : s ν b ^ 2 = (ν:ℝ) * exp b := by
  rw [s,if_neg h,mul_pow,sq_sqrt (by positivity),sq,← exp_add,add_halves]

theorem s_rate {ν : ℕ} (h : ν ≠ 0) {a db : ℝ} {b : ℝ → ℝ} (hb : HasDerivAt b db a) :
    HasDerivAt (fun t => s ν (b t)) (s ν (b a) * db / 2) a := by
  simp only [s,if_neg h]
  convert ((hb.div_const 2).exp.const_mul √(ν:ℝ)) using 1
  ring

/-- The mode with no spatial variation is a separate free particle. -/
def scaled (k b : ℝ) (ν : ℕ) (Q P : ℝ) :=
  if ν = 0 then 2*π/k*P^2 else 2*π*ν*exp b/k * (P^2+Q^2) + Q*P/2

theorem scaled_eq {ν : ℕ} (h : ν ≠ 0) (k b q p : ℝ) :
    scaled k b ν (qNew ν b q) (pNew ν b p) =
      oneMode k b ν q p + q*p/2 := by
  have hs := (s_pos ν b).ne'
  have hq : (s ν b * q) * (p / s ν b) = q*p := by field_simp
  rw [scaled,if_neg h,oneMode,qNew,pNew,hq,div_pow,mul_pow,s_sq h]
  rw [show 2*π*ν*exp b/k = 2*π/k*((ν:ℝ)*exp b) by ring, mul_assoc (2*π/k),
    mul_add,mul_div_cancel₀ _ (show (ν:ℝ)*exp b ≠ 0 by positivity)]
  ring

theorem one_form (k : ℝ) (ν : ℕ) (p : ℝ) {a db dq : ℝ} {b q : ℝ → ℝ}
    (hb : HasDerivAt b db a) (hq : HasDerivAt q dq a) :
    p * dq - oneMode k (b a) ν (q a) p * db =
      pNew ν (b a) p * deriv (fun t => qNew ν (b t) (q t)) a -
        scaled k (b a) ν (qNew ν (b a) (q a)) (pNew ν (b a) p) * db := by
  by_cases h : ν = 0
  · simp [h,pNew,qNew,s,scaled,oneMode,hq.deriv]
  have hd := (s_rate h hb).fun_mul hq
  rw [scaled_eq h]
  unfold pNew qNew
  rw [hd.deriv]
  have e : p / s ν (b a) * (s ν (b a) * db / 2 * q a + s ν (b a) * dq) =
      p * (db / 2 * q a + dq) := by
    have hs := (s_pos ν (b a)).ne'
    field_simp
  rw [e]
  ring

theorem angular (b : ℝ) (ν : ℕ) (q₁ q₂ p₁ p₂ : ℝ) :
    qNew ν b q₁ * pNew ν b p₂ - qNew ν b q₂ * pNew ν b p₁ =
      q₁*p₂ - q₂*p₁ := by
  have hs := (s_pos ν b).ne'
  unfold qNew pNew
  field_simp

#print axioms s_pos
#print axioms s_sq
#print axioms s_rate
#print axioms scaled
#print axioms scaled_eq
#print axioms one_form
#print axioms angular

end ADM.Gowdy.VolumeUV.Scale
