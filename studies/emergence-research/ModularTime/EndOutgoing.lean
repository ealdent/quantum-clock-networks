import ModularTime.EndSign

noncomputable section
namespace ModularTime.Endpoints
open Clifford
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {A B R : Op H}

variable {I K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {P : I → Op H} {Q : I → Op K} {x : H} {y : K} {i j : I}
    {l : List I} {o b c s t : ℝ} {d : ℕ}

/-- Two histories reaching the new layer at their last possible step.
The real correlation of the two new directions is the only unknown. -/
def Exit (left right : H) (offset a b corr : ℝ) : Prop :=
  ∃ u v w z : H, left=u+(a:ℂ) • w ∧ right=v+(b:ℂ) • z ∧
   (⟪u,v⟫_ℂ).re=offset ∧ ⟪w,v⟫_ℂ=0 ∧ ⟪u,z⟫_ℂ=0 ∧ (⟪w,z⟫_ℂ).re=corr

theorem Exit.value (a : Exit (run (l.map P) (P i x)) (P j (run (l.map P) x))
    o b c s) : high P x i j l = o+b*c*s := by
  obtain ⟨u,v,w,z,m,n,r,a,e,f⟩ := a
  simp only [high,m,n,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,a,e,mul_zero,add_zero,zero_add,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,r,f]
  ring

theorem spectrum (p : ∀ i, Bit (P i)) (q : ∀ i, Bit (Q i))
    (h : Half P Q x y d) (length : l.length=d)
    (a : Exit (run (l.map P) (P i x)) (P j (run (l.map P) x)) o b c s)
    (a' : Exit (run (l.map Q) (Q i y)) (Q j (run (l.map Q) y)) o b c t)
    (hb : b ≠ 0) (hc : c ≠ 0) (data : corr P x i j l=corr Q y i j l) : s=t := by
  have e := isolate p q h i j l length
  rw [data,sub_self,mul_zero,a.value,a'.value] at e
  exact mul_left_cancel₀ (mul_ne_zero hb hc)
    (add_left_cancel (sub_eq_zero.mp e.symm))

end ModularTime.Endpoints

