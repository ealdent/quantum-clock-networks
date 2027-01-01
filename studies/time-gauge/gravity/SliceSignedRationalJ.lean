import SliceSignedRationalSquare

/-! # Positive averaged double-pole coefficients and their ratios -/
noncomputable section
namespace ADM.Slice.Signed
open Filter Set Endpoint
open scoped Topology
set_option maxHeartbeats 700000

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  {m : Mean Ω} {a b h : C(Ω,ℝ)}

omit [CompactSpace Ω] in
theorem leading_pos (hb : ∀ ξ, 0 < b ξ) (hl : ∀ ξ, b ξ < a ξ) (ξ : Ω) :
    0 < leading hl ξ := div_pos ((hb ξ).trans (hl ξ)) (sub_pos.mpr (hl ξ))

theorem j_eq (m : Mean Ω) (a h : C(Ω,ℝ)) (n : ℕ) :
    j m a h n = m.avg (((n:ℝ)+1) • (h*a^n)) := by
  rw [map_smul,smul_eq_mul,j,Y]

theorem J_lower (m : Mean Ω) (hb : ∀ ξ, 0 < b ξ) (hl : ∀ ξ, b ξ < a ξ)
    (hh : ∀ ξ, 0 < h ξ) (n : ℕ) : j m a h n ≤ J m a b h n := by
  rw [j_eq,J]
  apply m.mono
  intro ξ
  rw [ContinuousMap.smul_apply,ContinuousMap.mul_apply,ContinuousMap.mul_apply,
    ContinuousMap.pow_apply,smul_eq_mul,squareCoeff_apply,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Rational.sq_lower (hb ξ) (hl ξ) n) (hh ξ).le

theorem J_upper (m : Mean Ω) (hb : ∀ ξ, 0 < b ξ) (hl : ∀ ξ, b ξ < a ξ)
    (hh : ∀ ξ, 0 < h ξ) (n : ℕ) :
    J m a b h n ≤ j m a (h * (leading hl)^2) n := by
  rw [j_eq,J]
  apply m.mono
  intro ξ
  simp only [ContinuousMap.smul_apply,ContinuousMap.mul_apply,ContinuousMap.pow_apply,
    smul_eq_mul,squareCoeff_apply]
  refine (mul_le_mul_of_nonneg_left (Rational.sq_upper (hb ξ) (hl ξ) n) (hh ξ).le).trans_eq ?_
  change h ξ * ((leading hl ξ)^2 * (((n:ℝ)+1)*a ξ^n)) = _
  ring

/-- Explicit error at all orders. -/
theorem J_error (m : Mean Ω) (hb : ∀ ξ, 0 < b ξ) (hl : ∀ ξ, b ξ < a ξ)
    (hh : ∀ ξ, 0 < h ξ) (n : ℕ) :
    |J m a b h n - j m a (h*(leading hl)^2) n| ≤
      ‖(2:ℝ) • (h*(leading hl)^3)‖ * M m a n := by
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (J_upper m hb hl hh n)),
    j_eq,J, ← map_sub,M,← smul_eq_mul _ (m.avg (a^n)),← map_smul]
  apply m.mono
  intro ξ
  let R := (2:ℝ) • (h*(leading hl)^3)
  have he : h ξ * (2*(leading hl ξ)^3) ≤ ‖R‖ := by
    refine le_trans ?_ ((le_abs_self (R ξ)).trans (R.norm_coe_le_norm ξ))
    simp only [R,ContinuousMap.smul_apply,ContinuousMap.mul_apply,ContinuousMap.pow_apply,
      smul_eq_mul]
    exact le_of_eq (by ring)
  simp only [ContinuousMap.smul_apply,ContinuousMap.mul_apply,ContinuousMap.pow_apply,
    ContinuousMap.sub_apply,smul_eq_mul,squareCoeff_apply]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (pow_nonneg ((hb ξ).trans (hl ξ)).le n))
  have hs : (leading hl ξ)^2 * (((n:ℝ)+1)*a ξ^n) - Rational.sq (a ξ) (b ξ) n ≤
      2*(leading hl ξ)^3*a ξ^n := Rational.sq_error (hb ξ) (hl ξ) n
  linarith only [mul_le_mul_of_nonneg_left hs (hh ξ).le]

namespace Peak
variable (p : Peak m a)
include p

theorem J_pos (hb : ∀ ξ, 0 < b ξ) (hl : ∀ ξ, b ξ < a ξ)
    (hh : ∀ ξ, 0 < h ξ) (n : ℕ) : 0 < J m a b h n :=
  (p.j_pos (fun ξ _ => hh ξ) n).trans_le (J_lower m hb hl hh n)

theorem J_bounds (hb : ∀ ξ, 0 < b ξ) (hl : ∀ ξ, b ξ < a ξ)
    (hh : ∀ ξ, 0 < h ξ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ,
      c*(((n:ℝ)+1)*M m a n) ≤ J m a b h n ∧ J m a b h n ≤ C*(((n:ℝ)+1)*M m a n) := by
  obtain ⟨c,hc,he⟩ := p.j_bounds (fun ξ _ => hh ξ)
  let w := h*(leading hl)^2
  have hw : ∀ ξ ∈ m.support, 0 < w ξ := fun ξ _ =>
    mul_pos (hh ξ) (pow_pos (leading_pos hb hl ξ) _)
  obtain ⟨_,_,ht⟩ := p.j_bounds hw
  refine ⟨c,‖w‖+1,hc,by positivity,fun n => ⟨(he n).1.trans (J_lower m hb hl hh n),?_⟩⟩
  have hn := p.M_pos n
  exact (J_upper m hb hl hh n).trans ((ht n).2.trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

theorem J_ratio (hb : ∀ ξ, 0 < b ξ) (hl : ∀ ξ, b ξ < a ξ)
    (hh : ∀ ξ, 0 < h ξ) (k : ℕ) :
    Tendsto (fun n => J m a b h (n-k) / J m a b h n) atTop (𝓝 1) :=
  p.perturbed_ratio (w:=h*(leading hl)^2)
    (fun ξ _ => mul_pos (hh ξ) (pow_pos (leading_pos hb hl ξ) _))
    (Eventually.of_forall (J_error m hb hl hh)) k

end Peak
#print axioms J_error
#print axioms Peak.J_pos
#print axioms Peak.J_bounds
#print axioms Peak.J_ratio
end ADM.Slice.Signed
