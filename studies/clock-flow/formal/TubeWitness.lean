import ClockFlow.Accelerating

/-! How analytic matrix entries enter the commutant test. The two
exterior vectors may be chosen with compact spectral support after
choosing a failed commutator. -/
noncomputable section
namespace ClockFlow.Lab
open Set Wedge Rays Tube
variable {A : Type*} [Monoid A] {M : ℝ → ℝ → Set A}
  {S : Set A} {a b c d x y u v l : ℝ}


structure Moving (M : ℝ → ℝ → Set A) where
  act : ℝ → ℝ → A ≃* A
  zero : ∀ X, act 0 0 X=X
  add : ∀ i j x y X, act i j (act x y X)=act (i+x) (j+y) X
  inside : ∀ a b x y i j X, X ∈ room M a b x y →
    act i j X ∈ room M (i+a) (j+b) (i+x) (j+y)

/-- The two orders of multiplication have boundary values in
opposite tubes. No commutation is assumed on the real plane. -/
def Entries (t : Moving M) :=
  ∀ X B x y, ¬ Commute (t.act x y X) B →
    ∃ L : A → ℂ, ∃ F G, Face 1 F ∧ Face (-1) G ∧
      L (B*t.act x y X) ≠ L (t.act x y X*B) ∧
      ∀ i j : ℝ, F (i,j)=L (B*t.act i j X) ∧ G (i,j)=L (t.act i j X*B)

theorem detectable (t : Moving M) (e : Entries t) : Detect M := by
  intro S u v x y _ _ h
  obtain ⟨Z,g,p⟩ := Set.not_subset.mp h
  rw [alg,mem_centralizer_iff] at p
  push_neg at p
  obtain ⟨B,b,k⟩ := p
  let X := t.act (-x) (-y) Z
  have r : X ∈ room M 0 0 u v := by
    have m := t.inside x y (x+u) (y+v) (-x) (-y) Z g
    simpa [X] using m
  have l : t.act x y X = Z := by simp [X,t.add,t.zero]
  obtain ⟨L,F,G,o,s,q,w⟩ := e X B x y (by
    rw [l]
    exact fun c => k c.symm.eq)
  refine ⟨F,G,o,s,?_,?_⟩
  · rwa [same,(w x y).1,(w x y).2]
  intro i j m
  have f : t.act i j X ∈ Edge M u v i j := by simpa [Edge] using t.inside _ _ _ _ i j X r
  rw [same,(w i j).1,(w i j).2,mem_centralizer_iff.mp (m f) B b]

end ClockFlow.Lab
