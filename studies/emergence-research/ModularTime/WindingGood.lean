import ModularTime.WindingDet

noncomputable section
namespace ModularTime.Windings
open Real

variable {t B h ρ u v w d f g : ℝ}

def limited (B u v d f : ℝ) :=
  |f*u| ≤ B ∧ |f*v| ≤ B ∧ |f*d| ≤ B ∧ |f*(d-u)| ≤ B

def good (t B h u v d f : ℝ) :=
  limited B u v d f ∧ loss t (f*u) (f*v) ≤ tol t h ^ 2

theorem signedChoice (A : good t B h u v d f) : ∃ f',
    good t B h u v d f' ∧ 0 ≤ S (f'*u) ∧ ∀ w, C (f'*w) = C (f*w) := by
  rcases le_total 0 (S (f*u)) with r | r
  · exact ⟨f,A,r,fun _ => rfl⟩
  · refine ⟨-f,?_,?_,fun w => by rw [neg_mul,cneg]⟩
    · simpa only [good,limited,neg_mul,abs_neg,flip] using A
    · rw [neg_mul,sneg]; linarith

theorem cluster (s : Scale t B ρ h) (A : good t B h u v d f)
    (A' : good t B h u v d g) (r : w = d ∨ w = d-u) :
    |C (f*w) - C (g*w)| ≤ 1/32 := by
  obtain ⟨F, H, pos, eq⟩ := signedChoice A
  obtain ⟨G, H', pos', eq'⟩ := signedChoice A'
  obtain ⟨_,i,j,a,b⟩ := locate s.angle s.positive.le H.2 pos
  obtain ⟨_,m,n,c,e⟩ := locate s.angle s.positive.le H'.2 pos'
  have := sameInteger s H.1.1 H.1.2.1 H'.1.1 H'.1.2.1 i j m n a b c e
  subst m
  rw [← eq,← eq']
  apply nearby s _ i a c
  rcases r with r|r
  · exact r.symm ▸ H.1.2.2.1
  · exact r.symm ▸ H.1.2.2.2

private lemma sq {x y : ℝ} (h : |x| ≤ y) : x^2 ≤ y^2 := by
  simpa using pow_le_pow_left₀ (abs_nonneg _) h 2

private lemma oneSide {x y : ℝ} (q : |C y| ≤ 1/8) :
    1/2 ≤ |C x| ∨ 1/2 ≤ |C (x-y)| := by
  by_contra! z
  have l : 3/4 ≤ S x^2 := by linarith [sq z.1.le,circle x]
  have m : 63/64 ≤ S y^2 := by linarith [sq q,circle y]
  have j : |S x*S y| ≤ 5/8 := by
    rw [show S x*S y = C (x-y) - C x*C y by rw [csub];ring]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    linarith [mul_le_mul (bc x) q (abs_nonneg _) (zero_le_one' ℝ)]
  have k := sq j
  rw [mul_pow] at k
  linarith [mul_le_mul l m (by norm_num) (sq_nonneg _)]

theorem anchor (s : Scale t B ρ h) (A : good t B h u v d f) :
    ∃ w, (w = d ∨ w = d-u) ∧ 1/2 ≤ |C (f*w)| := by
  obtain ⟨F,H,pos,eq⟩ := signedChoice A
  have z := (locate s.angle s.positive.le H.2 pos).1
  have a := oneSide (x := F*d) (y := F*u) (by linarith [s.width])
  rw [← mul_sub,eq,eq] at a
  rcases a with a|a
  · exact ⟨d,Or.inl rfl,a⟩
  · exact ⟨d-u,Or.inr rfl,a⟩

end ModularTime.Windings

