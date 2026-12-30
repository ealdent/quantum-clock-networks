import ModularTime.EndBoundary

noncomputable section
namespace ModularTime.Endpoints
open Clifford
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {A B R : Op H}

/-- At a lag that kills the new layer, the left history has a known
part, one sign-dependent return, and an orthogonal outgoing component. -/
def Isolated (left right : H) (offset : ℝ) (Y : ℂ) (b c s r : ℝ) : Prop :=
  ∃ u v w : H, left=u+((b:ℂ)*(c-Complex.I*r*s)) • v+w ∧
    (⟪u,right⟫_ℂ).re=offset ∧ ⟪v,right⟫_ℂ=Y ∧ ⟪w,right⟫_ℂ=0

variable {I K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {P : I → Op H} {Q : I → Op K} {x : H} {y : K} {d : ℕ}
  {i j : I} {l : List I} {o b c s r t : ℝ} {Y : ℂ}

theorem Isolated.value (k : Isolated (run (l.map P) (P i x)) (P j (run (l.map P) x))
    o Y b c s r) : high P x i j l = o+b*(c*Y.re-r*s*Y.im) := by
  obtain ⟨u,v,w,z,h,e,f⟩ := k
  rw [high,z,inner_add_left,inner_add_left,inner_smul_left,e,f,add_zero,Complex.add_re,h]
  simp [Complex.mul_re,Complex.mul_im]
  ring

/-- Equation (5) for the measured signed coefficient, allowing different
system spaces. The proper sublists are removed by real half-word data. -/
theorem resolve (p : ∀ i, Bit (P i)) (q : ∀ i, Bit (Q i))
    (h : Half P Q x y d) (length : l.length=d)
    (a : Isolated (run (l.map P) (P i x)) (P j (run (l.map P) x)) o Y b c s r)
    (a' : Isolated (run (l.map Q) (Q i y)) (Q j (run (l.map Q) y)) o Y b c s t) :
    2^d*(corr P x i j l-corr Q y i j l) = -b*s*Y.im*(r-t) := by
  rw [isolate p q h i j l length,a.value,a'.value]
  ring

theorem identifiable (p : ∀ i, Bit (P i)) (q : ∀ i, Bit (Q i))
    (h : Half P Q x y d) (length : l.length=d)
    (a : Isolated (run (l.map P) (P i x)) (P j (run (l.map P) x)) o Y b c s r)
    (a' : Isolated (run (l.map Q) (Q i y)) (Q j (run (l.map Q) y)) o Y b c s t)
    (hb : b ≠ 0) (hs : s ≠ 0) (hy : Y.im ≠ 0)
    (data : corr P x i j l=corr Q y i j l) : r=t := by
  have e := resolve p q h length a a'
  rw [data,sub_self,mul_zero] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb) hs) hy))

end ModularTime.Endpoints

