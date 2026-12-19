import Formal.RingSixPeak

/-!
In the layout 02,03,04 site 0 is the only three-link station. A single
linear dependence of three vectors at site 3 gives a whole family of
matrix equations. The same coefficients work at every hub input.
-/
noncomputable section
namespace RingSix

abbrev Hub (k : Type*) := H → D → D → V k

section Algebra
variable {k : Type*} [Field k]

def hub (G : Hub k) (h : H) (w : V k) : M k := fun i j => dot (G h i j) w

def fan (L R : D → M k) (G : Hub k) (W : D → D → V k) : Table k :=
  fun t s h a b => dot (L t a) (act (hub G h (W t s)) (R s b))

/-- The two matrices include the corresponding dependence coefficients. -/
structure Equation (A B C : H → M k) (P Q R S X Y : M k) (a b c : k) : Prop where
  nonzero : (∃ i j, X i j ≠ 0) ∨ (∃ i j, Y i j ≠ 0) ∨ c ≠ 0
  right : ∀ i j, X 0 i * R 0 j + X 1 i * R 1 j = a * S i j
  left : ∀ i j, Y i 0 * Q 0 j + Y i 1 * Q 1 j = b * P i j
  identity : ∀ h i j,
    A h i 0 * X 0 j + A h i 1 * X 1 j + (Y i 0 * B h 0 j + Y i 1 * B h 1 j) =
    c * C h i j

theorem expand_right (l : V k) (A : M k) (r s t : V k) (x y a : k)
    (p : ∀ i, x*r i+y*s i=a*t i) :
    dot l (act A r) * x + dot l (act A s) * y = a * dot l (act A t) := by
  simp only [dot,act]
  linear_combination (l 0*A 0 0+l 1*A 1 0) * p 0 + (l 0*A 0 1+l 1*A 1 1) * p 1

theorem expand_left (l r s t : V k) (x y a : k) (p : ∀ i, x*r i+y*s i=a*t i) :
    x * dot r l + y * dot s l = a * dot t l := by
  simp only [dot]
  linear_combination l 0 * p 0 + l 1 * p 1

theorem expand_center (G : Hub k) (h : H) (l r u v w : V k) (a b c : k)
    (p : ∀ i, a*u i+b*v i=c*w i) :
    a * dot l (act (hub G h u) r) + b * dot l (act (hub G h v) r) =
    c * dot l (act (hub G h w) r) := by
  let f : V k := fun j => dot l (act (fun i m => G h i m j) r)
  have d (z : V k) : dot l (act (hub G h z) r) = dot z f := by
    simp only [dot,act,hub,f]
    ring
  rw [d,d,d]
  exact expand_left _ _ _ _ _ _ _ p

theorem equation {A B C : H → M k} (P Q R S : M k) (G : Hub k) (u v w : V k)
    (da : det P ≠ 0) (db : det Q ≠ 0) (dc : det R ≠ 0) (dd : det S ≠ 0)
    (ra : ∀ h i j, A h i j = dot (P i) (act (hub G h u) (R j)))
    (rb : ∀ h i j, B h i j = dot (Q i) (act (hub G h v) (S j)))
    (rc : ∀ h i j, C h i j = dot (P i) (act (hub G h w) (S j))) :
    ∃ X Y a b c, Equation A B C P Q R S X Y a b c := by
  obtain ⟨a,b,c,ne,d⟩ := three_vectors u v w
  choose x y hx using fun i => decomposition (u := R 0) (v := R 1) dc (fun j => a*S i j)
  choose z t hz using fun i => decomposition (u := Q 0) (v := Q 1) db (fun j => b*P i j)
  let X : M k := ![x,y]
  let Y : M k := trn ![z,t]
  have p (i j : D) : X 0 i*R 0 j + X 1 i*R 1 j = a*S i j := congrFun (hx i) j
  have q (i j : D) : Y i 0*Q 0 j + Y i 1*Q 1 j = b*P i j := congrFun (hz i) j
  refine ⟨X,Y,a,b,c,?_,p,q,?_⟩
  · by_contra! f
    have e (i j) : a*S i j = 0 := by rw [← p,f.1,f.1]; ring
    have g (i j) : b*P i j = 0 := by rw [← q,f.2.1,f.2.1]; ring
    rcases ne with ha|hb|hc
    · exact dd (by simp [det,wedge,fun i j => (mul_eq_zero.mp (e i j)).resolve_left ha])
    · exact da (by simp [det,wedge,fun i j => (mul_eq_zero.mp (g i j)).resolve_left hb])
    · exact hc f.2.2
  intro h i j
  simp only [ra,rb,rc]
  rw [expand_right _ _ _ _ _ _ _ _ (p j), expand_left _ _ _ _ _ _ _ (q i)]
  exact expand_center _ _ _ _ _ _ _ _ _ _ d

end Algebra

namespace Equation
variable {A B C : H → M K} {P Q R S X Y : M K} {a b c : K}

theorem scale (p : Equation A B C P Q R S X Y a b c) (d : K) (n : d ≠ 0) :
    Equation A B C P Q R S (fun i j => X i j/d) (fun i j => Y i j/d) (a/d) (b/d) (c/d) := by
  refine ⟨?_,fun i j => ?_,fun i j => ?_,fun h i j => ?_⟩
  · rcases p.nonzero with ⟨i,j,q⟩|⟨i,j,q⟩|q
    · exact .inl ⟨_,_,div_ne_zero q n⟩
    · exact .inr (.inl ⟨_,_,div_ne_zero q n⟩)
    · exact .inr (.inr (div_ne_zero q n))
  · simp only [div_mul_eq_mul_div,← add_div,p.right]
  · simp only [div_mul_eq_mul_div,← add_div,p.left]
  · simp only [div_mul_eq_mul_div,← mul_div_assoc,← add_div,p.identity]

/-- Normalize the transformed system, including the two change-of-basis
    matrices. Normalizing just a,b,c need not bound the coefficients. -/
theorem normalize (p : Equation A B C P Q R S X Y a b c) :
    ∃ X' Y' a' b' c', Equation A B C P Q R S X' Y' a' b' c' ∧
      MB X' ∧ MB Y' ∧ Bdd c' ∧
      ((∃ i j, Strong (X' i j)) ∨ (∃ i j, Strong (Y' i j)) ∨ Strong c') := by
  let f : Option (Bool × D × D) → K
    | none => c
    | some (false,i,j) => X i j
    | some (true,i,j) => Y i j
  obtain ⟨m,h⟩ := scale_pick f
  have n : f m ≠ 0 := by
    rcases p.nonzero with ⟨i,j,q⟩|⟨i,j,q⟩|q
    · exact (h (some (false,i,j))).nz q
    · exact (h (some (true,i,j))).nz q
    · exact (h none).nz q
  refine ⟨_,_,_,_,_,p.scale _ n, fun i j => (h (some (false,i,j))).div,
    fun i j => (h (some (true,i,j))).div,(h none).div,?_⟩
  have u : Strong (f m / f m) := by rw [div_self n]; exact strong_one
  rcases m with _|⟨b,i,j⟩
  · exact .inr (.inr u)
  cases b
  · exact .inl ⟨i,j,u⟩
  · exact .inr (.inl ⟨i,j,u⟩)

end Equation
end RingSix
