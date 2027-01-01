import SliceSignedRationalBase

/-! # Single poles with a general continuous quadratic numerator -/
noncomputable section
namespace ADM.Slice.Signed
open Filter Set Endpoint
open scoped Topology
set_option maxHeartbeats 700000

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  {m : Mean Ω} {a b h : C(Ω,ℝ)}

def residue (A x U V W : C(Ω,ℝ)) : C(Ω,ℝ) := A * (U*x^2 + V*x + W)

/-- The shift by two avoids negative exponents, including at orders 0 and 1. -/
theorem H_shifted (m : Mean Ω) (hl : ∀ ξ, b ξ < a ξ) (U V W : C(Ω,ℝ)) (n : ℕ) :
    H m a b U V W (n+2) =
      Y m a (residue (leading hl) a U V W) n -
      Y m b (residue (trailing hl) b U V W) n := by
  rw [H,numeratorCoeff_add_two,linearCoeff_exact hl,linearCoeff_exact hl,
    linearCoeff_exact hl,Y,Y,← map_sub]
  apply congrArg m.avg
  unfold residue
  ring

theorem Y_of_le (m : Mean Ω) (hb : ∀ ξ, 0 < b ξ)
    (hl : ∀ ξ ∈ m.support, b ξ ≤ a ξ) (f : C(Ω,ℝ)) (n : ℕ) :
    |Y m b f n| ≤ ‖f‖ * M m a n := by
  have ht (ξ : Ω) (hξ : ξ ∈ m.support) : |(f*b^n) ξ| ≤ (‖f‖ • a^n) ξ := by
    simp only [ContinuousMap.mul_apply,ContinuousMap.smul_apply,ContinuousMap.pow_apply,
      abs_mul,abs_of_pos (pow_pos (hb ξ) n),smul_eq_mul]
    exact mul_le_mul (f.norm_coe_le_norm ξ) (pow_le_pow_left₀ (hb ξ).le (hl ξ hξ) n)
      (pow_nonneg (hb ξ).le _) (norm_nonneg _)
  have he : |m.avg (f*b^n)| ≤ m.avg (‖f‖ • a^n) := by
    rw [abs_le,neg_le]
    exact ⟨by rw [← map_neg]; exact m.mono_support fun ξ hξ => (neg_le_abs _).trans (ht ξ hξ),
      m.mono_support fun ξ hξ => (le_abs_self _).trans (ht ξ hξ)⟩
  simpa only [Y,M,map_smul,smul_eq_mul] using he

namespace Peak
variable (p : Peak m a)
include p

theorem lower_root_small (hb : ∀ ξ, 0 < b ξ) (hl : ∀ ξ, b ξ < a ξ) (f : C(Ω,ℝ)) :
    Tendsto (fun n => Y m b f n / M m a n) atTop (𝓝 0) := by
  obtain ⟨ξ,hξ,hm⟩ := m.maximizer b
  have ht : Tendsto (fun n => ‖f‖ * ((b ξ)^n / M m a n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (p.exponential_small (hb ξ).le ((hl ξ).trans_le (p.le ξ))).const_mul ‖f‖
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (p.M_pos n),← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (p.M_pos n).le
  have he : M m (ContinuousMap.const Ω (b ξ)) n = b ξ ^ n := by
    rw [M,show ContinuousMap.const Ω (b ξ)^n = ContinuousMap.const Ω (b ξ^n) by ext; simp,
      m.const]
  rw [← he]
  exact Y_of_le m hb (fun η hη => hm η hη) f n

theorem H_bound (hb : ∀ ξ, 0 < b ξ) (hl : ∀ ξ, b ξ < a ξ) (U V W : C(Ω,ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |H m a b U V W n| ≤ C * M m a n := by
  let A := residue (leading hl) a U V W
  let B := residue (trailing hl) b U V W
  let r := fun n => |H m a b U V W n| / M m a n
  let R := (‖A‖+‖B‖) / M m a 2
  let C := max (max 1 (r 0)) (max (r 1) R)
  refine ⟨C,lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_left _ _)),fun n => ?_⟩
  rw [← div_le_iff₀ (p.M_pos n)]
  match n with
  | 0 => exact (le_max_right _ _).trans (le_max_left _ _)
  | 1 => exact (le_max_left _ _).trans (le_max_right _ _)
  | i+2 =>
    refine le_trans ?_ (show R ≤ C from (le_max_right _ _).trans (le_max_right _ _))
    rw [H_shifted m hl]
    have hv : |Y m a A i - Y m b B i| ≤ (‖A‖+‖B‖)*M m a i := by
      rw [add_mul]
      exact (abs_sub _ _).trans (add_le_add (p.abs_Y A i)
        (Y_of_le m hb (fun ξ _ => (hl ξ).le) B i))
    unfold R
    rw [div_le_div_iff₀ (p.M_pos (i+2)) (p.M_pos 2)]
    exact (mul_le_mul_of_nonneg_right hv (p.M_pos 2).le).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (p.M_mul i 2) (by positivity))

theorem H_small (hb : ∀ ξ, 0 < b ξ) (hl : ∀ ξ, b ξ < a ξ) (U V W : C(Ω,ℝ))
    (hz : ∀ ξ ∈ m.support, a ξ = 1 → U ξ + V ξ + W ξ = 0) :
    Tendsto (fun n => H m a b U V W n / M m a n) atTop (𝓝 0) := by
  let A := residue (leading hl) a U V W
  let B := residue (trailing hl) b U V W
  have he : ∀ ξ ∈ m.support, a ξ = 1 → A ξ = 0 := by
    intro ξ hξ h
    simp only [A,residue,ContinuousMap.mul_apply,ContinuousMap.pow_apply,
      ContinuousMap.add_apply,h,one_pow,mul_one,hz ξ hξ h,mul_zero]
  have hs : Tendsto (fun n : ℕ => n-2) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (k+2)] with n hn
    omega
  have ht : Tendsto (fun n => Y m a A n / M m a n) atTop (𝓝 0) := p.concentration he
  have hv := (((ht.sub (p.lower_root_small hb hl B)).comp hs).mul (p.M_ratio 2))
  rw [sub_zero,zero_mul] at hv
  apply hv.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  change (Y m a A (n-2) / M m a (n-2) - Y m b B (n-2) / M m a (n-2)) *
    (M m a (n-2) / M m a n) = _
  rw [← sub_div,div_mul_div_cancel₀ (p.M_pos (n-2)).ne',
    ← show H m a b U V W ((n-2)+2) = Y m a A (n-2)-Y m b B (n-2) from H_shifted m hl U V W (n-2),
    Nat.sub_add_cancel hn]

end Peak
#print axioms H_shifted
#print axioms Peak.H_bound
#print axioms Peak.H_small
end ADM.Slice.Signed
