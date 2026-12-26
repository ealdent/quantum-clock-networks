import Formal.RingSixBright

/-!
One changed entry of a tensor product of two full two-by-two tables.
If the result factors through one Bell index both original tables
were rank one. Three explicit minors suffice.
-/
noncomputable section
namespace RingSix

def lowDot (T : D → D → M ℂ) :=
  ∃ L R : D → D → V ℂ, ∀ x y a b, T x y a b = dot (L x y) (R a b)

def det3 {k : Type*} [Field k] (a b c d e f g h i : k) :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

theorem minor_dot {k : Type*} [Field k] (a b c x y z : V k) :
    det3 (dot a x) (dot a y) (dot a z)
         (dot b x) (dot b y) (dot b z)
         (dot c x) (dot c y) (dot c z) = 0 := by
  simp only [det3,dot]; ring

variable {P Q : M ℂ}
theorem changed_tensor {T : D → D → M ℂ} (p : Full P) (q : Full Q) (m : lowDot T)
    (top : T 0 0 0 0 ≠ P 0 0 * Q 0 0)
    (bg : ∀ x y a b, ¬(x = 0 ∧ y = 0 ∧ a = 0 ∧ b = 0) → T x y a b = P x a * Q y b) :
    det P = 0 ∧ det Q = 0 := by
  obtain ⟨L,R,h⟩ := m
  have d (a b c d e f : D) := minor_dot (L 0 0) (L 0 1) (L 1 0) (R a b) (R c d) (R e f)
  simp only [← h] at d
  have u := d 0 1 1 0 1 1
  have v := d 0 0 0 1 1 1
  have w := d 0 0 1 0 1 1
  simp only [bg 0 0 0 1 (by decide),bg 0 0 1 0 (by decide),bg 0 0 1 1 (by decide),
    bg 0 1 0 0 (by decide),bg 0 1 0 1 (by decide),bg 0 1 1 0 (by decide),bg 0 1 1 1 (by decide),
    bg 1 0 0 0 (by decide),bg 1 0 0 1 (by decide),bg 1 0 1 0 (by decide),bg 1 0 1 1 (by decide),
    det3] at u v w
  have g : det P * det Q = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (p 0 1) (q 0 1))
    simp only [det,wedge]
    linear_combination -u
  have n := sub_ne_zero.mpr top
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (q 0 1) (q 1 1)) n)
    simp only [det,wedge] at g ⊢
    linear_combination v - Q 0 1*P 0 0*g
  · apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (p 0 1) (p 1 1)) n)
    simp only [det,wedge] at g ⊢
    linear_combination -w - P 0 1*Q 0 0*g

/-- Equality of row ratios, including both orders of the indices. -/
theorem separated {k : Type*} [Field k] {A : M k} (d : det A = 0) (x y a b : D) :
    A x a*A y b=A x b*A y a := by
  simp only [det,wedge] at d
  rcases casesD x with rfl|rfl <;> rcases casesD y with rfl|rfl <;>
    rcases casesD a with rfl|rfl <;> rcases casesD b with rfl|rfl <;>
      first | ring1 | linear_combination d | linear_combination -d

theorem ratio_rows (p : Full P) (d : det P = 0) (x y a : D) :
    P x a = P x 0 / P y 0 * P y a := by
  rw [div_mul_eq_mul_div,eq_div_iff (p y 0),separated d]

variable {R : D → M ℂ} {N : Bend ℂ} {U : H → M ℂ} {W : D → D → V ℂ}

theorem path_low (p : Exceptions (path U W N R) P Q) : det P = 0 ∧ det Q = 0 := by
  refine changed_tensor (T := fun x y => path U W N R 0 0 (x,y)) p.l p.r
    ⟨fun x y => pencil U (W 0 0) (x,y),fun a b => act (N 0 a) (R 0 b),fun _ _ _ _ => rfl⟩
    (p.same 0) (fun x y a b n => p.rest 0 0 (x,y) a b ?_)
  exact fun z => n ⟨congrArg Prod.fst z.2.1,congrArg Prod.snd z.2.1,z.2.2⟩

theorem path_det (p : Exceptions (path U W N R) P Q) (i : D) :
    det (N i i) ≠ 0 ∧ det (R i) ≠ 0 := by
  have f := p.same i
  have n := mul_ne_zero (sub_ne_zero.mpr f) (mul_ne_zero (p.l 0 i) (p.r 1 (flip i)))
  have q : path U W N R i i (hh i) i i * path U W N R i i mid i (flip i) -
      path U W N R i i (hh i) i (flip i) * path U W N R i i mid i i ≠ 0 := by
    rw [p.rest _ _ mid _ _ (fun z => mid_ne _ z.2.1),
      p.rest _ _ (hh i) _ (flip i) (fun z => flip_ne _ z.2.2.2),
      p.rest _ _ mid _ _ (fun z => mid_ne _ z.2.1)]
    have eq := separated (path_low p).2 i 1 i (flip i)
    convert n using 1
    simp only [hh,mid]
    linear_combination P i i*P 0 i*eq
  simp only [path,apply_det] at q
  obtain ⟨d,r⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp q).2
  refine ⟨d,?_⟩
  rcases casesD i with rfl|rfl
  · exact r
  · change wedge (R 1 1) (R 1 0) ≠ 0 at r
    rwa [wedge_swap (R 1 0),neg_ne_zero] at r

theorem path_flat (p : Exceptions (path U W N R) P Q) (i j h : D) (n : i ≠ h ∨ j ≠ h) :
    ∀ k, pencil U (W i j) (hh h) k =
      (P h 0 / P 0 0 * (Q h 0 / Q 1 0)) * pencil U (W i j) mid k := by
  let a := P h 0 / P 0 0 * (Q h 0 / Q 1 0)
  have b (w) : path U W N R i j (hh h) i w = a * path U W N R i j mid i w := by
    rw [p.rest _ _ (hh h) _ _ (fun z => n.elim
      (fun m => m (congrArg Prod.fst z.2.1).symm)
      (fun m => m (z.1.trans (congrArg Prod.fst z.2.1).symm))),
      p.rest _ _ mid _ _ (fun z => mid_ne _ z.2.1)]
    simp only [hh,mid,a]
    rw [ratio_rows p.l (path_low p).1 h 0 i,ratio_rows p.r (path_low p).2 h 1 w]
    ring
  let z : V ℂ := fun k => pencil U (W i j) (hh h) k - a*pencil U (W i j) mid k
  have f (w) : dot z (act (N i i) (R j w)) = 0 := by
    have c := b w
    simp only [z,path,dot] at c ⊢
    linear_combination c
  have e : z = 0 := by
    by_contra q
    have d := dot_zero (f 0) (f 1) q
    rw [wedge_act] at d
    exact mul_ne_zero (path_det p i).1 (path_det p j).2 d
  exact fun k => sub_eq_zero.mp (congrFun e k)

theorem path_not_flat (p : Exceptions (path U W N R) P Q) (i : D) :
    ¬∀ k, pencil U (W i i) (hh i) k =
      (P i 0/P 0 0*(Q i 0/Q 1 0))*pencil U (W i i) mid k := by
  intro z
  apply p.same i
  have b : path U W N R i i (hh i) i i =
      (P i 0/P 0 0*(Q i 0/Q 1 0))*path U W N R i i mid i i := by
    simp only [path,dot,z]
    ring
  rw [b,p.rest _ _ mid _ _ (fun h => mid_ne _ h.2.1)]
  calc
    _ = (P i 0 / P 0 0 * P 0 i) * (Q i 0 / Q 1 0 * Q 1 i) := by simp only [mid]; ring
    _ = _ := by rw [← ratio_rows p.l (path_low p).1,← ratio_rows p.r (path_low p).2]

/-- A calibrated row of the path cannot change both constant amplitudes. -/
theorem full_path (p : Exceptions (path U W N R) P Q) : False := by
  obtain ⟨a,b,c,q,h⟩ := three_vectors (W 0 0) (W 1 1) (W 0 1)
  have m := pencil_combo (U := U) h
  have n : a = 0 := by
    by_contra g
    apply path_not_flat p 0
    intro k
    have e := m (hh 0) k
    rw [path_flat p 1 1 0 (by decide),path_flat p 0 1 0 (by decide)] at e
    apply mul_left_cancel₀ g
    linear_combination e - (P 0 0/P 0 0*(Q 0 0/Q 1 0)) * m mid k
  have t : b = 0 := by
    by_contra g
    apply path_not_flat p 1
    intro k
    have e := m (hh 1) k
    rw [path_flat p 0 0 1 (by decide),path_flat p 0 1 1 (by decide)] at e
    apply mul_left_cancel₀ g
    linear_combination e - (P 1 0/P 0 0*(Q 1 0/Q 1 0)) * m mid k
  have v := (q.resolve_left (not_not.mpr n)).resolve_left (not_not.mpr t)
  have d (k) : pencil U (W 0 1) mid k = 0 := by
    have e := m mid k
    simpa [n,t,v] using e.symm
  have f := p.rest 0 1 mid 0 0 (by decide)
  apply mul_ne_zero (p.l 0 0) (p.r 1 0)
  exact f.symm.trans (by simp only [path,dot,d,zero_mul,zero_add])

end RingSix
