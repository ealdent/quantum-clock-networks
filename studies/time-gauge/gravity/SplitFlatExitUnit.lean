import SplitFlatExitBound

/-! # An explicit normalized sum of translated two-particle packets -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000
variable {n : ℕ}

def u (n : ℕ) : Finite.Space :=
  ((Real.sqrt (count n) * count n : ℝ) : ℂ)⁻¹ •
    ∑ x : Cell n, Finite.embed (packet x)

private theorem scale_ne (n : ℕ) : ((Real.sqrt (count n) * count n : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr (count_pos n)) (count_pos n)).ne'

theorem u_inner (n : ℕ) (v : Finite.Space) :
    ((Real.sqrt (count n) * count n : ℝ) : ℂ) * ⟪u n,v⟫_ℂ =
      ∑ x : Cell n, ⟪Finite.embed (packet x),v⟫_ℂ := by
  rw [u,inner_smul_left,map_inv₀,Complex.conj_ofReal,mul_inv_cancel_left₀ (scale_ne n),sum_inner]

theorem u_packet (hn : 20 ≤ n) (x : Cell n) :
    ⟪u n,Finite.embed (packet x)⟫_ℂ = (Real.sqrt (count n) : ℂ) := by
  apply mul_left_cancel₀ (scale_ne n)
  rw [u_inner]
  simp only [Finite.realizes.inner,packet_gram hn,sum_ite_eq',mem_univ,↓reduceIte]
  rw [←Complex.ofReal_mul,←Complex.ofReal_pow,mul_right_comm,←sq,Real.sq_sqrt (count_pos n).le,sq]

private theorem card_complex (n : ℕ) : (Fintype.card (Cell n) : ℂ) = (count n : ℂ) := by
  rw [←card_site,Complex.ofReal_natCast]

theorem u_norm (hn : 20 ≤ n) : ‖u n‖ = 1 := by
  have hi : ⟪u n,u n⟫_ℂ = 1 := by
    nth_rw 2 [u]
    rw [inner_smul_right,inner_sum]
    simp only [u_packet hn,sum_const,card_univ,nsmul_eq_mul,card_complex]
    rw [mul_comm (count n : ℂ),←Complex.ofReal_mul,inv_mul_cancel₀ (scale_ne n)]
  have he : (⟪u n,u n⟫_ℂ).re = ‖u n‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (u n)
  rw [hi,Complex.one_re] at he
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (he.symm.trans (one_pow 2).symm)

theorem u_common (n : ℕ) (v : Repeat.State) (b : ℂ)
    (h : ∀ x : Cell n, Grid.gram (packet x) v = b) :
    (Real.sqrt (count n) : ℂ) * ⟪u n,Finite.embed v⟫_ℂ = b := by
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (count_pos n).ne')
  rw [←mul_assoc,mul_comm (count n : ℂ),←Complex.ofReal_mul,u_inner]
  simp only [Finite.realizes.inner,h,sum_const,card_univ,nsmul_eq_mul,card_complex]

theorem u_bound (n : ℕ) (v : Repeat.State) (C : ℝ)
    (h : ∀ x : Cell n, ‖Grid.gram (packet x) v‖ ≤ C) :
    ‖⟪u n,Finite.embed v⟫_ℂ‖ ≤ (Real.sqrt (count n))⁻¹ * C := by
  have hc := count_pos n
  have hs := Real.sqrt_pos.mpr hc
  have h₀ := norm_sum_le univ (fun x : Cell n => ⟪Finite.embed (packet x),Finite.embed v⟫_ℂ)
  rw [←u_inner,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hs hc)] at h₀
  have hs' : (∑ x : Cell n, ‖⟪Finite.embed (packet x),Finite.embed v⟫_ℂ‖) ≤ ∑ _x : Cell n, C :=
    sum_le_sum fun x _ => by rw [Finite.realizes.inner]; exact h x
  have h₁ := h₀.trans hs'
  rw [sum_const,card_univ,nsmul_eq_mul,card_site,mul_comm (Real.sqrt _),mul_assoc] at h₁
  exact (le_inv_mul_iff₀ hs).mpr ((mul_le_mul_iff_right₀ hc).mp h₁)

#print axioms u
#print axioms u_inner
#print axioms u_packet
#print axioms u_norm
#print axioms u_common
#print axioms u_bound
end ADM.Split.FlatPair
