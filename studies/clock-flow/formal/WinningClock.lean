import ClockFlow.SpectralOffer

/-! Actual orthogonal far projections of a finite Hermitian law.
The tests all use this same clock and the same source. -/
noncomputable section
namespace ClockFlow.Quadrature
open Real Distance Finset Sustained
variable {q : ℝ} {m i j : ℕ}

variable {s : Finset ℕ} {C : ℝ}

def far (q C : ℝ) (m : ℕ) (s : Finset ℕ) (n : ℕ) :=
  (1 : Space m →L[ℝ] Space m) - (near q C m s n).starProjection

theorem separate (q C : ℝ) (m : ℕ) (s : Finset ℕ) (h : i ≤ j) :
    far q C m s j ((clock q m^i) (packet q C m s 1)) = 0 := by
  rw [far,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
    Submodule.starProjection_eq_self_iff.mpr (localize _ _ _ _ h),sub_self]

theorem unit (m : ℕ) : ‖ground m‖^2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_option]
  simp [ground]

theorem overlap (q C : ℝ) (m : ℕ) (s : Finset ℕ) :
    inner ℝ (ground m) (packet q C m s 1) = 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fintype.sum_option]
  simp [ground,packet]

namespace Sample
variable (D : Sample q m s) (h : 2*q^(m+1) < 1-q) (a : s.Nonempty) (r : 0 < C)
include D h a r

theorem energy (p : ℝ → ℝ) (c : ℝ) :
    ‖c • ground m-packet q C m s p‖^2 = (c-p (pole q))^2+C*law q m s (p^2) := by
  have t : law q m s (p^2) = (∑ j ∈ range (m+1), density q m (node (m+1) j) *
    (weight q s (node (m+1) j)*p (node (m+1) j)^2)) / (↑(m+1:ℕ):ℝ) := rfl
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_option,t,Finset.sum_range,← mul_div_assoc,
    mul_sum,sum_div]
  simp only [PiLp.sub_apply,PiLp.smul_apply,ground,packet,LinearMap.coe_mk,AddHom.coe_mk,
    PiLp.toLp_apply,Option.elim_none,Option.elim_some,smul_eq_mul,mul_zero,mul_one,
    one_mul,zero_sub,norm_neg,Real.norm_eq_abs,sq_abs]
  congr 1
  apply sum_congr rfl
  intro j _
  have b := positive D.pos D.small h (inside (m+1) j)
  have e := D.regular a (inside (m+1) j)
  have g : 0 < weight q s (node (m+1) j) := by linarith
  rw [mul_pow,amp,sq_sqrt (by positivity)]
  simp only [point,Option.elim_some,Nat.cast_succ]
  ring

theorem source_size : ‖packet q C m s 1‖^2 = 1+C := by
  have t := D.energy h a r 1 0
  simpa only [zero_smul,zero_sub,norm_neg,Pi.one_apply,neg_sq,one_pow,law,mul_one,D.normalized] using t

omit a in
theorem win (z : i ∈ s) :
    C*rate q s i/(1+C*rate q s i) ≤ ‖far q C m s i (ground m)‖^2 := by
  have u : (near q C m s i).starProjection (ground m) ∈ near q C m s i := by
    rw [Submodule.starProjection_apply]
    exact Subtype.property _
  obtain ⟨p,v,w⟩ := u
  rw [far,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,← w]
  have e := D.energy h ⟨i,z⟩ r p 1
  rw [one_smul] at e
  rw [e]
  exact D.distance z h C r v

end Sample
end ClockFlow.Quadrature
