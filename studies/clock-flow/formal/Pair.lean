import ClockFlow.Order

/-! Infer a two-valued Hermitian kernel from two common pair readings.
The algebraic part even works over complex readings without positivity. -/
noncomputable section
namespace ClockFlow

variable {P : Type*} {K : Matrix P P ℂ} {a b r s f g : ℂ}

/-- Unit amplitude at the cut. x and y can depend on the pair.
The readout is minus the required shift at the cut. -/
def Two (a b r f : ℂ) : Prop :=
  ∃ x y : ℂ, x + r*a*y = 1 ∧ y + r*b*x = 1 ∧ f = r*(x+y)

theorem Two.equation (h : Two a b r f) :
    (1-r^2*a*b)*f = 2*r-r^2*(a+b) := by
  obtain ⟨x,y,hx,hy,hf⟩ := h
  linear_combination (1-r^2*a*b)*hf + r*(1-r*b)*hx + r*(1-r*a)*hy

theorem Two.compare {u v : ℂ} (h : Two a b r f) (k : Two u v r f)
    (hr : r ≠ 0) : (a+b)-(u+v) = f*(a*b-u*v) := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  linear_combination h.equation - k.equation

theorem two_values {u v : ℂ} (ha : Two a b r f) (hb : Two a b s g)
    (hu : Two u v r f) (hv : Two u v s g) (hr : r ≠ 0) (hs : s ≠ 0) (hne : f ≠ g) :
    (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  have e := ha.compare hu hr
  have e' := hb.compare hv hs
  have prod : a*b = u*v := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (f-g)*(a*b-u*v) = 0 by linear_combination e'-e)).resolve_left
    exact sub_ne_zero.mpr hne
  have sum : a+b = u+v := by
    apply sub_eq_zero.mp
    simpa [prod] using e
  have roots : (u-a)*(u-b) = 0 := by linear_combination prod - u*sum
  rcases mul_eq_zero.mp roots with t | t
  · exact Or.inl ⟨sub_eq_zero.mp t, by linear_combination -sum - t⟩
  · exact Or.inr ⟨sub_eq_zero.mp t, by linear_combination -sum - t⟩

/-- The two settings have nonzero strength and distinct readouts. -/
structure Pairs (K : Matrix P P ℂ) (r s f g : ℂ) : Prop where
  diag : ∀ i, K i i = 0
  first : r ≠ 0
  second : s ≠ 0
  different : f ≠ g
  data : ∀ i j, i ≠ j → Two (K i j) (K j i) r f ∧ Two (K i j) (K j i) s g

def mean (a b : ℂ) := (a+b)/2
def halfGap (a b : ℂ) := (a-b)/2

/-- Calibrate every contact by minus h and the reference by plus h. -/
def center [DecidableEq P] (K : Matrix P P ℂ) (h : ℂ) : Matrix P P ℂ :=
  recenter K (fun _ => -h) h

theorem centered [DecidableEq P] (K : Matrix P P ℂ) (h : ℂ)
    {i j : P} (ne : i ≠ j) : center K h i j = K i j - h := by
  simp [center, recenter, ne]

theorem Pairs.dichotomy [DecidableEq P] (d : Pairs K r s f g)
    {p q : P} (hp : p ≠ q) :
    let h := mean (K p q) (K q p)
    let c := halfGap (K p q) (K q p)
    (c = 0 ∧ center K h = 0) ∨ Scores (center K h) c := by
  intro h c
  have hd : ∀ i, center K h i i = 0 := by
    intro i
    simp [center, recenter, d.diag]
  have off : ∀ i j, i ≠ j →
      (center K h i j = c ∧ center K h j i = -c) ∨
      (center K h i j = -c ∧ center K h j i = c) := by
    intro i j hij
    obtain ⟨hr, hs⟩ := d.data p q hp
    obtain ⟨hr', hs'⟩ := d.data i j hij
    rw [centered K h hij, centered K h hij.symm]
    rcases two_values hr hs hr' hs' d.first d.second d.different with ⟨e,u⟩ | ⟨e,u⟩
    · left
      rw [e,u]
      unfold c h halfGap mean
      constructor <;> ring
    · right
      rw [e,u]
      unfold c h halfGap mean
      constructor <;> ring
  by_cases z : c = 0
  · left
    refine ⟨z, ?_⟩
    ext i j
    change center K h i j = 0
    by_cases e : i = j
    · exact e ▸ hd _
    rcases off i j e with ⟨t,_⟩ | ⟨t,_⟩ <;> simp [t,z]
  right
  refine ⟨z, hd, ?_, ?_⟩
  · intro i j
    by_cases e : i = j
    · subst j
      simp [hd]
    rcases off i j e with ⟨t,u⟩ | ⟨t,u⟩ <;> simp [t,u]
  · intro i j e
    rcases off i j e with ⟨t,_⟩ | ⟨_,t⟩
    · exact Or.inl t
    · exact Or.inr t

theorem real_and_skew (h : K.IsHermitian) (i j : P) :
    star (mean (K i j) (K j i)) = mean (K i j) (K j i) ∧
    star (halfGap (K i j) (K j i)) = -halfGap (K i j) (K j i) := by
  simp only [mean, halfGap, star_add, star_sub, star_div₀, star_ofNat, h.apply]
  constructor <;> ring

end ClockFlow
