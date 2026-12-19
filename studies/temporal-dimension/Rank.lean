import Std

/-!
Local response matrices. Rows label physical readouts, columns independently
available perturbation directions. This file treats matrix entries as given
scalars. It does not infer the underlying process, prove differentiability,
or assert that a shared response is time. No finite dimension is needed.
-/

open Lean.Grind Std
namespace SharedResponse
variable {I J R : Type} [Field R]

/-- Minor with first row r and first column c as anchors. -/
def minor (A : I → J → R) (r i : I) (c j : J) : R :=
  A r c * A i j - A r j * A i c

/-- A common linear response, allowing the zero matrix. -/
def factors (A : I → J → R) : Prop :=
  ∃ (gain : I → R) (axis : J → R), ∀ i j, A i j = gain i * axis j

def anchored (A : I → J → R) (r : I) (c : J) (i : I) (j : J) : R :=
  (A i c * (A r c)⁻¹) * A r j

variable {A B : I → J → R} {r : I} {c : J}

theorem minor_zero (h : factors A) (r i : I) (c j : J) :
    minor A r i c j = 0 := by
  obtain ⟨g,l,e⟩ := h
  unfold minor
  simp only [e]
  grind

theorem anchored_factors (A : I → J → R) (r : I) (c : J) :
    factors (anchored A r c) :=
  ⟨fun i => A i c * (A r c)⁻¹, A r, fun _ _ => rfl⟩

theorem anchored_error (h : A r c ≠ 0) (i : I) (j : J) :
    A r c * (A i j - anchored A r c i j) = minor A r i c j := by
  have e := Field.mul_inv_cancel h
  unfold anchored minor
  grind

theorem anchored_exact (h : A r c ≠ 0) (i : I) (j : J)
    (m : minor A r i c j = 0) : A i j = anchored A r c i j := by
  have e := anchored_error h i j
  rw [m] at e
  rcases Field.of_mul_eq_zero e with f|f
  · exact False.elim (h f)
  · grind

theorem anchor_preserved (h : A r c ≠ 0) (i : I) (j : J) :
    A r j = anchored A r c r j ∧ A i c = anchored A r c i c :=
  ⟨anchored_exact h _ _ (by unfold minor; grind),
   anchored_exact h _ _ (by unfold minor; grind)⟩

/-- Checking the minors touching one nonzero pivot suffices. -/
theorem pivot_iff (h : A r c ≠ 0) :
    factors A ↔ ∀ i j, minor A r i c j = 0 := by
  constructor
  · exact fun f i j => minor_zero f r i c j
  · intro all
    have e : A = anchored A r c :=
      funext (fun i => funext (fun j => anchored_exact h i j (all i j)))
    exact e.symm ▸ anchored_factors A r c

/-- Rank at most one, including empty or zero tables. -/
theorem all_minors_iff :
    factors A ↔ ∀ r i c j, minor A r i c j = 0 := by
  constructor
  · exact minor_zero
  · intro e
    by_cases nz : ∃ r c, A r c ≠ 0
    · obtain ⟨p,q,h⟩ := nz
      exact (pivot_iff h).mpr (fun i j => e p i q j)
    · refine ⟨fun _ => 0, fun _ => 0, ?_⟩
      intro i j
      have hz : A i j = 0 := Classical.byContradiction (fun h => nz ⟨i,j,h⟩)
      rw [hz]; grind

/-- Recover the common differential and gains up to one nonzero joint scale.
The table must be nonzero; at a singular point no direction is inferred. -/
theorem unique_scale (h : A r c ≠ 0) (g g' : I → R) (x x' : J → R)
    (e : ∀ i j, A i j = g i * x j) (e' : ∀ i j, A i j = g' i * x' j) :
    ∃ s : R, s ≠ 0 ∧ (∀ j, x' j = s * x j) ∧ (∀ i, g i = s * g' i) := by
  have hg : g r ≠ 0 := by
    intro hz
    have he := e r c
    rw [hz] at he
    grind
  have hk : g' r ≠ 0 := by
    intro hz
    have he := e' r c
    rw [hz] at he
    grind
  have hx : x c ≠ 0 := by
    intro hz
    have he := e r c
    rw [hz] at he
    grind
  let s := g r * (g' r)⁻¹
  have hs : s * g' r = g r := by
    have h1 := Field.inv_mul_cancel hk
    unfold s
    grind
  have hn : s ≠ 0 := by
    intro hz
    rw [hz] at hs
    grind
  have xeq : ∀ j, x' j = s * x j := by
    intro j
    have h1 := e r j
    have h2 := e' r j
    have h3 : g' r * (x' j - s * x j) = 0 := by grind
    rcases Field.of_mul_eq_zero h3 with ht|ht
    · exact False.elim (hk ht)
    · grind
  refine ⟨s,hn,xeq,?_⟩
  intro i
  have h1 := e i c
  have h2 := e' i c
  rw [xeq c] at h2
  have h3 : x c * (g i - s * g' i) = 0 := by grind
  rcases Field.of_mul_eq_zero h3 with ht|ht
  · exact False.elim (hx ht)
  · grind

section Ordered
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- A positive calibration for every readout is stronger than rank one.
Common orientation means every lab puts pivot stimulus c on the same side
as lab r. This condition excludes rows with no response. -/
theorem common_orientation (h : A r c ≠ 0) :
    (∃ (g : I → R) (x : J → R), (∀ i, 0 < g i) ∧ (∀ i j, A i j = g i * x j)) ↔
    factors A ∧ ∀ i, 0 < A r c * A i c := by
  constructor
  · rintro ⟨g,x,p,e⟩
    refine ⟨⟨g,x,e⟩,?_⟩
    intro i
    have h1 : x c ≠ 0 := by
      intro hz
      have h2 := e r c
      rw [hz] at h2
      grind
    rw [e r c, e i c]
    have hp := p r
    have hq := p i
    rcases LinearOrder.trichotomy 0 (x c) with t|t|t
    · exact OrderedRing.mul_pos (OrderedRing.mul_pos hp t) (OrderedRing.mul_pos hq t)
    · exact False.elim (h1 t.symm)
    · exact OrderedRing.mul_pos_of_neg_of_neg
        (OrderedRing.mul_neg_of_pos_of_neg hp t) (OrderedRing.mul_neg_of_pos_of_neg hq t)
  · rintro ⟨f,p⟩
    refine ⟨fun i => A i c * (A r c)⁻¹, A r, ?_, ?_⟩
    · intro i
      rcases OrderedRing.mul_pos_iff.mp (p i) with ⟨a,b⟩|⟨a,b⟩
      · exact OrderedRing.mul_pos b (Field.IsOrdered.inv_pos_iff.mpr a)
      · exact OrderedRing.mul_pos_of_neg_of_neg b (Field.IsOrdered.inv_neg_iff.mpr a)
    · intro i j
      exact anchored_exact h i j (minor_zero f r i c j)


/-- A symmetric interval test, equivalent to |a| ≤ m. -/
def within (a m : R) : Prop := -m ≤ a ∧ a ≤ m

theorem radius_nonneg {a m : R} (h : within a m) : 0 ≤ m := by
  unfold within at h
  grind

theorem within_neg {a m : R} (h : within a m) : within (-a) m := by
  unfold within at *
  grind

theorem within_mul {a b m n : R} (h : within a m) (k : within b n) :
    within (a*b) (m*n) := by
  have hm := radius_nonneg h
  have p := OrderedRing.mul_le_mul_of_nonneg_left k.2 hm
  have q := OrderedRing.mul_le_mul_of_nonneg_left k.1 hm
  have id : m*(-n) = -(m*n) := by grind
  have id' : (-m)*b = -(m*b) := by grind
  unfold within
  by_cases hb : 0 ≤ b
  · have s := OrderedRing.mul_le_mul_of_nonneg_right h.1 hb
    have t := OrderedRing.mul_le_mul_of_nonneg_right h.2 hb
    grind
  · have hb' : b ≤ 0 := by grind
    have s := OrderedRing.mul_le_mul_of_nonpos_right h.1 hb'
    have t := OrderedRing.mul_le_mul_of_nonpos_right h.2 hb'
    grind

theorem within_sub {a b m n : R} (h : within a m) (k : within b n) :
    within (a-b) (m+n) := by
  unfold within at *
  grind

theorem within_unscale {p x s e : R} (he : 0 ≤ e) (hs : 0 < s)
    (hp : s ≤ p ∨ p ≤ -s) (h : within (p*x) (s*e)) : within x e := by
  unfold within at *
  have id : p * (-e) = -(p * e) := by grind
  have id' : (-s) * e = -(s*e) := by grind
  rcases hp with hpos|hneg
  · have pos : 0 < p := by grind
    have t := OrderedRing.mul_le_mul_of_nonneg_right hpos he
    have l := (Field.IsOrdered.mul_le_mul_iff_of_pos_left (a := -e) (b := x) pos)
    have r' := (Field.IsOrdered.mul_le_mul_iff_of_pos_left (a := x) (b := e) pos)
    grind
  · have neg : p < 0 := by grind
    have t := OrderedRing.mul_le_mul_of_nonneg_right hneg he
    have l := (Field.IsOrdered.mul_le_mul_iff_of_neg_left (a := x) (b := -e) neg)
    have r' := (Field.IsOrdered.mul_le_mul_iff_of_neg_left (a := e) (b := x) neg)
    grind

/-- Given an anchor of magnitude ≥ s and anchored minors of magnitude
≤ s·ε, the explicit factorization is uniformly ε-close. -/
theorem stable_pivot {s ε : R} (hs : 0 < s) (he : 0 ≤ ε)
    (hp : s ≤ A r c ∨ A r c ≤ -s)
    (hm : ∀ i j, within (minor A r i c j) (s*ε)) :
    factors (anchored A r c) ∧
      ∀ i j, within (A i j - anchored A r c i j) ε := by
  refine ⟨anchored_factors A r c,?_⟩
  intro i j
  have hn : A r c ≠ 0 := by grind
  apply within_unscale he hs hp
  rw [anchored_error hn]
  exact hm i j

/-- If two numbers are comparable in magnitude with the second one
larger, the first is that number multiplied by a signed contraction. -/
theorem contraction {u v : R} (h : within u v ∨ within u (-v)) :
    ∃ l : R, within l 1 ∧ u = l*v := by
  by_cases hv : v = 0
  · refine ⟨0,?_,?_⟩ <;> unfold within at * <;> grind
  have q : u * v⁻¹ * v = u := by
    have t := Field.inv_mul_cancel hv
    grind
  refine ⟨u*v⁻¹,?_,q.symm⟩
  have e : v * (u * v⁻¹) = u := by grind
  rcases h with h|h
  · have hn := radius_nonneg h
    have hp : 0 < v := by grind
    apply within_unscale (s := v) (p := v) (by grind) hp (by grind)
    rw [e,Semiring.mul_one]
    exact h
  · have hn := radius_nonneg h
    have hp : 0 < -v := by grind
    apply within_unscale (s := -v) (p := v) (by grind) hp (by grind)
    rw [e,Semiring.mul_one]
    exact h

theorem comparable (u v : R) :
    (∃ l : R, within l 1 ∧ u = l*v) ∨ (∃ l : R, within l 1 ∧ v = l*u) := by
  by_cases h : within u v ∨ within u (-v)
  · exact Or.inl (contraction h)
  · exact Or.inr (contraction (by unfold within at *; grind))

/-- Error after eliminating the smaller comparison row. -/
theorem reduced_row {ε l a b u v : R}
    (hl : within l 1) (ha : within (a-u) ε) (hb : within (b-v) ε)
    (e : v = l*u) : within (b-l*a) (ε+ε) := by
  have p := within_mul hl ha
  rw [Semiring.one_mul] at p
  have id : b-l*a = (b-v) - l*(a-u) := by grind
  rw [id]
  exact within_sub hb p

theorem minor_bound_of_relation {ε M l : R} {i : I} {j : J}
    (bound : ∀ k a, within (A k a) M)
    (error : ∀ k a, within (A k a - B k a) ε)
    (hl : within l 1) (h : ∀ k, B i k = l * B r k) :
    within (minor A r i c j) (4*M*ε) := by
  have row (k : J) := reduced_row hl (error r k) (error i k) (h k)
  have u := within_mul (bound r c) (row j)
  have v := within_mul (bound r j) (row c)
  have id : minor A r i c j =
      A r c * (A i j - l * A r j) - A r j * (A i c - l * A r c) := by
    unfold minor
    grind
  have id' : 4*M*ε = M*(ε+ε)+M*(ε+ε) := by grind
  rw [id,id']
  exact within_sub u v

/-- Quantitative obstruction. If every measured entry has magnitude ≤ M
and B has rank at most one, then a uniform error bound ε forces every
measured minor to have magnitude ≤ 4 M ε. We need no bound on B. -/
theorem minor_bound {ε M : R} (fb : factors B)
    (bound : ∀ k a, within (A k a) M)
    (error : ∀ k a, within (A k a - B k a) ε)
    (r i : I) (c j : J) : within (minor A r i c j) (4*M*ε) := by
  obtain ⟨g,x,e⟩ := fb
  rcases comparable (g i) (g r) with ⟨l,hl,e'⟩|⟨l,hl,e'⟩
  · apply minor_bound_of_relation bound error hl
    intro a
    rw [e i a,e r a,e']
    grind
  · have e2 : ∀ a, B r a = l * B i a := by
      intro a
      rw [e r a,e i a,e']
      grind
    have id : minor A r i c j = -(minor A i r c j) := by
      unfold minor
      grind
    rw [id]
    exact within_neg (minor_bound_of_relation bound error hl e2)

theorem exclusion {ε M : R} (bound : ∀ k a, within (A k a) M)
    {i : I} {j : J} (h : ¬ within (minor A r i c j) (4*M*ε)) :
    ¬∃ B, factors B ∧ ∀ k a, within (A k a - B k a) ε := by
  rintro ⟨B,f,e⟩
  exact h (minor_bound f bound e r i c j)


/-- The four in minor_bound is uniformly optimal. For every proposed
nonnegative smaller constant k, use M=8 and ε=4−k. -/
theorem sharp_four (k : R) (hk : 0 ≤ k) (h4 : k < 4) :
    ∃ (M ε : R) (A B : Bool → Bool → R), 0 < M ∧ 0 < ε ∧
    factors B ∧ (∀ i j, within (A i j) M) ∧
    (∀ i j, within (A i j - B i j) ε) ∧
    k*M*ε < minor A false true false true := by
  let d := 4-k
  let F : Bool → Bool → R := fun i j => if i = j then 8 else 8-2*d
  let G : Bool → Bool → R := fun _ _ => 8-d
  have hd : 0 < d := by unfold d; grind
  refine ⟨8,d,F,G,by grind,hd,?_,?_,?_,?_⟩
  · exact ⟨fun _ => 8-d, fun _ => 1, fun _ _ => (Semiring.mul_one _).symm⟩
  · intro i j
    unfold F d within
    split <;> grind
  · intro i j
    unfold F G d within
    split <;> grind
  · have eq : minor F false true false true = k*8*d + 4*(d*d) := by
      simp [minor,F,d]
      grind
    have hh := OrderedRing.mul_pos hd hd
    rw [eq]
    grind

end Ordered

/-- Coefficient on the (i,j,k) directions of α ∧ dα, where D i j
denotes the supplied i-derivative of the component α j. -/
def twist (a : I → R) (D : I → I → R) (i j k : I) : R :=
  a i * (D j k - D k j) + a j * (D k i - D i k) + a k * (D i j - D j i)

/-- Algebraic transformation law under a space-dependent rescaling.
Here h is the multiplier value and g its derivative at a point. -/
theorem twist_scale (a : I → R) (D : I → I → R) (h : R) (g : I → R) (i j k : I) :
    twist (fun l => h*a l) (fun l m => g l*a m + h*D l m) i j k =
      h * (h * twist a D i j k) := by
  unfold twist
  grind

/-- If h·α has symmetric first derivatives and h is nonzero then
α ∧ dα vanishes. This proves the necessary algebraic implication.
The analytic mixed-derivative theorem is not invoked. -/
theorem mixed_necessary (a : I → R) (D : I → I → R) {h : R} (g : I → R) (hn : h ≠ 0)
    (mix : ∀ i j, g i * a j + h * D i j = g j * a i + h * D j i)
    (i j k : I) : twist a D i j k = 0 := by
  have eq := twist_scale a D h g i j k
  have zero : twist (fun l => h*a l) (fun l m => g l*a m + h*D l m) i j k = 0 := by
    simp only [twist]
    rw [mix j k, mix k i, mix i j]
    grind
  rw [eq] at zero
  rcases Field.of_mul_eq_zero zero with z|z
  · exact False.elim (hn z)
  rcases Field.of_mul_eq_zero z with z'|z'
  · exact False.elim (hn z')
  exact z'

/-- Pointwise response α=dz−x dy. Coordinates are numbered 0,1,2. -/
def contact (x : R) (i : Fin 3) : R :=
  if i = 2 then 1 else if i = 1 then -x else 0

def contactD (R : Type) [Field R] (i j : Fin 3) : R :=
  if i = 0 ∧ j = 1 then -1 else 0

theorem contact_twist (x : R) :
    twist (contact x) (contactD R) 0 1 2 = -1 := by
  simp [twist,contact,contactD]
  grind

/-- Despite being the common response of one or many proportional
rows, this form admits no nonvanishing scalar multiplier giving
symmetric mixed partials. It is not itself an exact gradient. -/
theorem contact_obstruction (x : R) :
    ¬∃ (h : R) (g : Fin 3 → R), h ≠ 0 ∧
      ∀ i j, g i*contact x j + h*contactD R i j =
             g j*contact x i + h*contactD R j i := by
  rintro ⟨h,g,hn,mix⟩
  have t := mixed_necessary (contact x) (contactD R) g hn mix 0 1 2
  rw [contact_twist] at t
  exact Field.zero_ne_one (by grind : (0:R) = 1)



#print axioms minor_zero
#print axioms anchored_factors
#print axioms anchored_error
#print axioms anchored_exact
#print axioms anchor_preserved
#print axioms pivot_iff
#print axioms all_minors_iff
#print axioms unique_scale
#print axioms common_orientation
#print axioms radius_nonneg
#print axioms within_neg
#print axioms within_sub
#print axioms within_mul
#print axioms within_unscale
#print axioms stable_pivot
#print axioms contraction
#print axioms comparable
#print axioms reduced_row
#print axioms minor_bound_of_relation
#print axioms minor_bound
#print axioms exclusion
#print axioms sharp_four
#print axioms twist_scale
#print axioms mixed_necessary
#print axioms contact_twist
#print axioms contact_obstruction
end SharedResponse
