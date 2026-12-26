import ClockFlow.Pair

/-! A single common reading on triples, including the small-sample caveat. -/
noncomputable section
namespace ClockFlow
variable {P : Type*} {K : Matrix P P ℂ} {c r s f g t z : ℂ} {i j k : P}

def Three (K : Matrix P P ℂ) (i j k : P) (t z : ℂ) : Prop :=
  ∃ x y w : ℂ,
    x + t*(K i j*y + K i k*w) = 1 ∧
    y + t*(K j i*x + K j k*w) = 1 ∧
    w + t*(K k i*x + K k j*y) = 1 ∧
    z = t*(x+y+w)

def Triples (K : Matrix P P ℂ) (t z : ℂ) : Prop :=
  ∀ i j k, i ≠ j → j ≠ k → i ≠ k → Three K i j k t z

theorem Three.cycle (h : Three K i j k t z) (a : Scores K c)
    (hij : K i j = c) (hjk : K j k = c) (hki : K k i = c) : z = 3*t := by
  obtain ⟨x,y,w,hx,hy,hw,hz⟩ := h
  rw [hij, a.skew i k, hki] at hx
  rw [a.skew j i, hij, hjk] at hy
  rw [hki, a.skew k j, hjk] at hw
  linear_combination hz + t*hx + t*hy + t*hw

theorem Three.ordered (h : Three K i j k t z) (a : Scores K c)
    (hij : K i j = c) (hjk : K j k = c) (hik : K i k = c) :
    (1+3*(t*c)^2)*z = t*(3+(t*c)^2) := by
  obtain ⟨x,y,w,hx,hy,hw,hz⟩ := h
  rw [hij, hik] at hx
  rw [a.skew j i, hij, hjk] at hy
  rw [a.skew k i, hik, a.skew k j, hjk] at hw
  linear_combination (1+3*(t*c)^2)*hz + t*(1+t*c)^2*hx +
    t*(1-(t*c)^2)*hy + t*(1-t*c)^2*hw

/-- With a specified target instead of exchangeability, three sites suffice. -/
theorem noTriangle_of_target (a : Scores K c) (h : Triples K t z) (ht : t ≠ 0)
    (e : (1+3*(t*c)^2)*z = t*(3+(t*c)^2)) : NoTriangle K c := by
  intro i j k hij hjk hki
  have v := h i j k (a.ne hij) (a.ne hjk) (a.ne hki).symm
  rw [v.cycle a hij hjk hki] at e
  have bad : 8*t^3*c^2 = 0 := by linear_combination e
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 ht))
    (pow_ne_zero 2 a.nonzero)) bad

/-- Four sites guarantee a comparison triple with a different value
if any directed triangle is present. No numerical target is required. -/
theorem noTriangle_of_uniform [Fintype P] (n : 4 ≤ Fintype.card P)
    (a : Scores K c) (h : Triples K t z) (ht : t ≠ 0) : NoTriangle K c := by
  intro i j k hij hjk hki
  obtain ⟨d,di,dj,dk⟩ := fourth n i j k
  obtain ⟨u,v,w,h1,h2,h3⟩ := a.transitive_three hij hjk hki di dj dk
  have q := h u v w (a.ne h1) (a.ne h2) (a.ne h3)
  exact noTriangle_of_target a h ht (q.ordered a h1 h2 h3) i j k hij hjk hki

/-- Low-order scalar tests, with a pivot pair used just to fix notation. -/
theorem reconstruct [Fintype P] [DecidableEq P] (n : 4 ≤ Fintype.card P)
    (data : Pairs K r s f g) {p q : P} (hp : p ≠ q)
    (test : Triples (center K (mean (K p q) (K q p))) t z) (ht : t ≠ 0) :
    let B := center K (mean (K p q) (K q p))
    let d := halfGap (K p q) (K q p)
    (d = 0 ∧ B = 0) ∨ (d ≠ 0 ∧ ∃ l, Line B d l) := by
  rcases data.dichotomy hp with flat | a
  · exact Or.inl flat
  · exact Or.inr ⟨a.nonzero, a.line (noTriangle_of_uniform n a test ht)⟩

end ClockFlow
