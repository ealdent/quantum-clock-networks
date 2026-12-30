import ModularTime.EndExpand

noncomputable section
namespace ModularTime.Endpoints
open Clifford
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {A B R : Op H}

theorem gram {ι : Type*} (S : Finset ι) (c : ι → ℝ)
    (P : ι → Op H) (p : ∀ i, Bit (P i)) (x : H) :
    ‖∑ i ∈ S, (c i:ℂ) • P i x‖^2 =
       ∑ i ∈ S, ∑ j ∈ S, c i*c j*signed (P i) (mean (P j)) x := by
  have t := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ i ∈ S, (c i:ℂ) • P i x)
  rw [RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow] at t
  have u := congrArg Complex.re t.symm
  simp only [Complex.ofReal_re,sum_inner,inner_sum,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.re_sum,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero] at u
  rw [u]
  simp only [pair _ (p _),mul_assoc,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [← inner_conj_symm (P j x) (P i x),Complex.conj_re]

theorem three (A : Op H) (r : Bit R) (b : Bit B) (x : H) :
    2 * signed A (ignored R (mean B)) x =
      (⟪R (A x),R (B x)+B (R x)⟫_ℂ).re := by
  have t := expansion (l:=[R]) A b (by simpa) x
  simpa [read,run,inner_add_right,r.sym,r.inv] using t

/-- Linear observable for the signed test. The residual uses the true pair
mean, but the data on the left are affine in measured probabilities. -/
theorem centered (A : Op H) (r : Bit R) (b : Bit B) (x : H) (c d : ℝ) :
    2*(signed A (ignored R (mean B)) x - signed A (mean R) x*d
          - c*signed R (mean B) x + c*d) =
    (⟪R (A x),defect R B (signed R (mean B) x) x⟫_ℂ).re +
        2*(signed A (mean R) x-c)*(signed R (mean B) x-d) := by
  have p := three A r b x
  rw [vector,inner_sub_right,inner_smul_right,r.sym (A x) x]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.re_ofNat,Complex.im_ofNat,Complex.mul_im,mul_zero,zero_mul,sub_zero,
    zero_add]
  rw [← pair A r]
  linarith

end ModularTime.Endpoints

