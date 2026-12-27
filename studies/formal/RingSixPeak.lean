import Formal.RingSixPlane

/-!
After freezing the isolated stations and choosing scalar Gram rows, the
two extreme assignments remain detectable while every other response
has the same vanishing order. This is a statement about amplitudes.
-/
noncomputable section
namespace RingSix

abbrev Table (k : Type*) := D → D → H → M k
def hh (i : D) : H := (i,i)
def mid : H := (0,1)
theorem mid_ne (i : D) : mid ≠ hh i := by fin_cases i <;> decide

structure Peak (e : K) (i : D) (F : H → M K) : Prop where
  top : Strong (F (hh i) i i)
  rest : ∀ h a b, ¬(h = hh i ∧ a = i ∧ b = i) → F h a b ≍ₛ e

structure Peaks (e : K) (F : Table K) : Prop where
  small : Tiny e
  nz : e ≠ 0
  on : ∀ i, Peak e i (F i i)
  off : ∀ i j, i ≠ j → ∀ h a b, F i j h a b ≍ₛ e

variable {e : K} {i j : D} {F : H → M K} {S : Table K}

theorem Peak.mixed (p : Peak e i F) (a b : D) : F mid a b ≍ₛ e :=
  p.rest _ _ _ (fun h => mid_ne _ h.1)
theorem Peak.row (p : Peak e i F) (h : H) (b : D) : F h (flip i) b ≍ₛ e :=
  p.rest _ _ _ (fun w => flip_ne _ w.2.1)
theorem Peak.col (p : Peak e i F) (h : H) (a : D) : F h a (flip i) ≍ₛ e :=
  p.rest _ _ _ (fun w => flip_ne _ w.2.2)

theorem Peak.right (p : Peak e i F) (R : M K) (r : MB R)
    (Z : H → M K) (z : ∀ h, MB (Z h))
    (ident : ∀ h a b, F h a b = dot (Z h a) (R b)) :
    Rim e (R i) (R (flip i)) := by
  refine ⟨r _,r _,⟨Z (hh i) i,z _ _,?_,?_⟩,⟨Z mid i,z _ _,?_,?_⟩⟩
  · rw [← ident]; exact p.top
  · rw [← ident]; exact (p.col _ _).low
  · rw [← ident]; exact (p.mixed _ _).low
  · rw [← ident]; exact p.mixed _ _

theorem Peaks.off_order (p : Peaks e S) (i : D) (h : H) (a b : D) :
    S i (flip i) h a b ≍ₛ e := p.off _ _ (flip_ne _).symm _ _ _

theorem Peaks.all_bdd (p : Peaks e S) (i j : D) (h : H) (a b : D) :
    Bdd (S i j h a b) := by
  by_cases w : i = j
  · subst j
    by_cases c : h = hh i ∧ a = i ∧ b = i
    · obtain ⟨rfl,rfl,rfl⟩ := c; exact (p.on _).top.bdd
    · exact ((p.on i).rest _ _ _ c).bdd p.small.bdd
  exact (p.off i j w _ _ _).bdd p.small.bdd

variable {x y z w a b c : K}

theorem solve_first (p : x + y + (z + w) = a) (q : y ≼ₛ e) (r : z ≼ₛ e)
    (s : w ≼ₛ e) (t : a ≼ₛ e) : x ≼ₛ e := by
  have v := (t.sub (r.add s)).sub q
  rwa [← p,add_sub_cancel_right,add_sub_cancel_right] at v

theorem tiny_of_same (d : e ≠ 0) (u : y ≍ₛ e) (t : Tiny (x*y/e)) : Tiny x := by
  rw [mul_div_assoc] at t
  have k := u.div d
  simpa only [mul_inv_cancel_right₀ k.ne] using t.mul k.inv.bdd

/-- A four-cell test for a crossed link. -/
theorem peak_det (p : Peaks e S) (i : D) : det (S i i (hh i)) ≍ₛ e := by
  have u := p.on i
  rcases casesD i with rfl|rfl
  · exact ((u.col (hh 0) (flip 0)).left u.top).det_sub
      ((u.col _ 0).low.mul (u.row _ 0).low) p.small p.nz
  · exact ((u.col (hh 1) (flip 1)).right u.top).det_sub
      ((u.row _ 1).low.mul (u.col _ 1).low) p.small p.nz

theorem Peaks.no_cross (p : Peaks e S)
    (d : det (S 0 0 (0,0))*det (S 1 1 (1,1)) =
      det (S 0 1 (0,1))*det (S 1 0 (1,0))) : False := by
  have m (i j : D) (h : i ≠ j) : det (S i j (i,j)) ≼ₛ e*e := by
    have u := fun a b => (p.off i j h (i,j) a b).low
    exact ((u 0 0).mul (u 1 1)).sub ((u 0 1).mul (u 1 0))
  have q := ((peak_det p 0).mul (peak_det p 1)).high
  change e*e ≼ₛ det (S 0 0 (0,0))*det (S 1 1 (1,1)) at q
  rw [d] at q
  have s := q.trans ((m 0 1 (by decide)).mul (m 1 0 (by decide)))
  have t := p.small.mul p.small.bdd
  exact (s.unit_or (mul_ne_zero p.nz p.nz) t.bdd).not_tiny t

/-- If a coefficient matrix carries a large off-diagonal entry, it
    transfers a small vector into a large one at an extreme ratio. -/
theorem rim_transfer {u v p q : V K} (t : Tiny e) (ne : e ≠ 0)
    (r : Rim e u v) (s : Rim e p q) (ex : x ≼ₛ e) (ey : Strong y)
    (ez : z ≼ₛ e) (ew : Bdd w)
    (a : ∀ i, x*u i + y*v i = c*q i)
    (b : ∀ i, z*u i + w*v i = c*p i) :
    wedge u v ≼ₛ e ∧ Strong (wedge p q) := by
  have l := r.lower t ne
  have h := r.entries t ne
  obtain ⟨j,hj⟩ := s.alive
  have cu : c ≼ₛ wedge u v := by
    apply Below.of_right _ hj
    rw [← b]
    exact ((ez.trans l).right (r.main j)).add ((h j).left ew)
  have eq : y * wedge u v = c * wedge u q := by
    rw [← wedge_comb x]
    have k : comb x u y v = fun i => c*q i := funext a
    rw [k]; unfold wedge; ring
  have d : wedge u q ≼ₛ wedge p q :=
    (((s.entries t ne) 1).left (r.main 0)).sub (((s.entries t ne) 0).left (r.main 1))
  have d' : wedge u v ≼ₛ c*wedge p q := by
    apply Below.of_mul _ ey
    rw [eq]
    exact (below_refl _).mul d
  have unit := (d'.trans (cu.scale _)).unit_or (l.nz ne) (s.main.wedge s.off)
  refine ⟨d'.trans ?_,unit⟩
  obtain ⟨f,hf,hu,hv⟩ := r.sees
  have cs (m n : K) (em : m ≼ₛ e) (bn : Bdd n) (g : V K)
      (k : ∀ i, m*u i + n*v i = c*g i) : c*dot f g ≼ₛ e := by
    have h' := (em.right hu.bdd).add (hv.left bn)
    rw [← dot_comb,show comb m u n v = fun i => c*g i from funext k] at h'
    rwa [show c*dot f g = dot f (fun i => c*g i) by simp only [dot]; ring]
  have i := cs _ _ ez ew p b
  have j' := cs _ _ ex ey.bdd q a
  obtain ⟨k,hk⟩ := dot_alive r.main hf (by rw [dot_comm]; exact hu)
  apply Below.of_mul _ hk
  rcases casesD k with rfl|rfl
  · rw [show f 0*(c*wedge p q) = c*dot f p*q 1-c*dot f q*p 1 by simp only [dot,wedge]; ring]
    exact (i.right (s.off 1)).sub (j'.right (s.main 1))
  · rw [show f 1*(c*wedge p q) = c*dot f q*p 0-c*dot f p*q 0 by simp only [dot,wedge]; ring]
    exact (j'.right (s.main 0)).sub (i.right (s.off 0))

end RingSix
