import ModularTime.AreaShiftStability

/-! A finite comparison with a slowly varying correction. The same bound holds
without any regularity assumption on the exact matrix eigenvalue D. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Shift
open Real Set
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

structure Approx (D F : ℝ → ℝ) (R h δ : ℝ) : Prop extends Edge D where
  cap : D 1 ≤ R
  radius : 0 < R
  small : 4*h ≤ R
  size : 0 ≤ h
  error : 0 ≤ δ
  near : ∀ x ∈ Icc (0:ℝ) 1, |D x-R| ≤ h
  precision : ∀ x ∈ Icc (0:ℝ) 1, |D x-F x| ≤ δ
  lip : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |F x-F y| ≤ h*|x-y|

variable {D F : ℝ → ℝ} {R h δ b u t : ℝ}

def margin (R h δ : ℝ) := δ + 3*h^2/R

theorem Approx.lower (a : Approx D F R h δ) (hu : 0 < u) (hur : u ≤ R)
    (ht : u ≤ t) :
    F (u/R) - margin R h δ ≤ balance (D (u/t)) t := by
  have hs := share hu ht
  have hl := (abs_le.mp (a.lip _ hs _ (share hu hur))).1
  have hp := (abs_le.mp (a.precision _ hs)).1
  have hh : h*|u/t-u/R| ≤ h*|t-R|/R :=
    (mul_le_mul_of_nonneg_left (transfer a.radius hu ht) a.size).trans_eq
      (mul_div_assoc _ _ _).symm
  have hb := absorb a.radius a.size a.small (a.near _ hs) (hu.trans_le ht)
  rw [balance_sq _ (hu.trans_le ht),margin]
  linarith only [hl,hp,hh,hb]

theorem Approx.upper (a : Approx D F R h δ) (hu : 0 < u) (hur : u ≤ R)
    (hb : 0 ≤ b) (hbr : b ≤ R) :
    payoff D b u R ≤ F (b/R)-b+margin R h δ := by
  have hr := a.radius
  have hs := share hu hur
  have hb' : b/R ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hb hr.le,(div_le_one hr).mpr hbr⟩
  have hl := (abs_le.mp (a.lip _ hs _ hb')).2
  rw [← sub_div,abs_div,abs_of_pos hr,← mul_div_assoc] at hl
  have hp := (abs_le.mp (a.precision _ hs)).2
  have hh := pow_le_pow_left₀ (abs_nonneg _) (a.near _ hs) 2
  rw [sq_abs,← neg_sub R,neg_sq] at hh
  have ht := div_le_div_of_nonneg_right hh (by positivity : 0 ≤ 2*R)
  have hv := back hr hu hur h b
  rw [payoff,balance_sq _ hr,balance_sq b hu,margin]
  have hm : 3*h^2/R = h^2/(2*R)+h^2/(2*R)+2*h^2/R := by ring
  rw [hm]
  linarith only [hl,hp,hv,ht,show 0 ≤ 2*h^2/R by positivity]

end ModularTime.Gowdy.HistoryReader.Shift
