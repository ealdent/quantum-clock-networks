import Formal.RingSixSpan

/-!
Bounded two-by-two matrices, their shadows, and estimates relative
to a common scale. A test against a triple with independent shadows
can be removed from either side of a small product.
-/
noncomputable section
namespace RingSix

def MS (A : M K) (d : K) := ∀ i, VS (A i) d
def tops (A : Triple K) : Triple ℂ := fun i => sm (A i)
structure Free (A : Triple K) : Prop where
  finite : ∀ i, MB (A i)
  free : LinearIndependent ℂ (tops A)

variable {A B C : M K} {x d e : K} {T : Triple K}

theorem MB.sub (a : MB A) (b : MB B) : MB (A-B) := fun i j => (a i j).sub (b i j)
theorem MB.smul (a : MB A) (b : Bdd x) : MB (x • A) := fun i j => b.mul (a i j)
theorem MB.mm (a : MB A) (b : MB B) : MB (RingSix.mm A B) := fun i => b.trn.act (a i)
theorem MB.adj (a : MB A) : MB (RingSix.adj A) := by
  intro i j
  rcases casesD i with rfl|rfl <;> rcases casesD j with rfl|rfl
  · exact a 1 1
  · exact (a 0 1).neg
  · exact (a 1 0).neg
  · exact a 0 0
theorem MB.pair (a : MB A) (b : MB B) : Bdd (RingSix.pair A B) :=
  ((a.mm b) 0 0).add ((a.mm b) 1 1)
theorem MB.tri (a : MB A) (b : MB B) (c : MB C) : Bdd (RingSix.tri A B C) := (a.mm b).pair c
theorem MB.one (a : MB A) : MS A 1 := fun i j => (a i j).one

theorem MS.bdd (p : MS A d) (q : Bdd d) : MB A := fun i => (p i).bdd q
theorem MS.sub (p : MS A d) (q : MS B d) : MS (A-B) d := fun i j => (p i j).sub (q i j)
theorem MS.plus (p : MS A d) (q : MS B d) : MS (A+B) d := fun i j => (p i j).add (q i j)
theorem MS.smul (p : MS A d) (q : Bdd x) : MS (x • A) d := fun i j => (p i j).left q
theorem MS.mul (p : MS A d) (q : MS B e) : MS (mm A B) (d*e) := by
  intro i j
  rw [mm_apply]
  exact (p i).dot (VS.trn q j)
theorem MS.left (p : MS A d) (q : MB B) : MS (mm B A) d := by simpa using q.one.mul p
theorem MS.right (p : MS A d) (q : MB B) : MS (mm A B) d := by simpa using p.mul q.one
theorem MS.shrink (p : MS A d) (q : Tiny d) : sm A = 0 :=
  funext fun i => funext fun j => ((p i j).tiny q).sh
theorem MS.trace (p : MS A d) : tr A ≼ₛ d := (p 0 0).add (p 1 1)

theorem sh_sm_sub (p : MB A) (q : MB B) : sm (A-B) = sm A - sm B :=
  funext fun i => funext fun j => sh_sub (p i j) (q i j)
theorem sh_sm_scale (p : Bdd x) (q : MB B) : sm (x • B) = sh x • sm B :=
  funext fun i => funext fun j => sh_mul p (q i j)
theorem sh_pair (p : MB A) (q : MB B) : sh (pair A B) = pair (sm A) (sm B) := by
  rw [pair,tr,sh_add ((p.mm q) 0 0) ((p.mm q) 1 1)]
  change tr (sm (mm A B)) = _
  rw [sh_mm p q]; rfl
theorem sh_tri (p : MB A) (q : MB B) (r : MB C) : sh (tri A B C) = tri (sm A) (sm B) (sm C) := by
  rw [tri,sh_pair (p.mm q) r,sh_mm p q]; rfl

theorem MB.live (p : MB A) (h : sm A ≠ 0) : ∃ i j, Strong (A i j) := by
  obtain ⟨i,j,n⟩ := ms_nonzero h
  exact ⟨i,j,(p i j).sh_ne.mp n⟩

theorem maximize (A : M K) : ∃ i j, MS A (A i j) := by
  obtain ⟨⟨i,j⟩,h⟩ := scale_pick (fun p : H => A p.1 p.2)
  exact ⟨i,j,fun r s => h (r,s)⟩

theorem tiny_ratio (n : ¬x ≼ₛ d) : Tiny (x⁻¹*d) := by
  have h := (below_total x d).resolve_left n
  rw [← div_eq_inv_mul]
  apply h.div.cases.resolve_right
  intro p
  exact n (below_of_div (by rw [← inv_div]; exact p.inv.bdd)
    (by intro e; exact p.ne (by rw [e,zero_div])))

theorem MS.via_scale (f : ∀ a : K, MB (a • A) → Tiny (a*d) → sm (a • A) = 0) : MS A d := by
  obtain ⟨i,j,h⟩ := maximize A
  suffices A i j ≼ₛ d from fun k l => (h k l).trans this
  by_contra n
  have nz : A i j ≠ 0 := fun e => n (by rw [e]; exact below_zero _)
  have q : MB ((A i j)⁻¹ • A) := fun k l => by
    change Bdd ((A i j)⁻¹*A k l)
    rw [← div_eq_inv_mul]
    exact (h k l).div
  have e := congrFun (congrFun (f _ q (tiny_ratio n)) i) j
  change sh ((A i j)⁻¹*A i j) = 0 at e
  rw [inv_mul_cancel₀ nz,sh_one] at e
  exact one_ne_zero e

theorem MS.stretch_zero (h : MS A d) (u : Tiny (x*d)) : sm (x • A) = 0 :=
  MS.shrink (d := x*d) (fun i j => (below_refl x).mul (h i j)) u

theorem Free.remove_right (b : Free T) (f : ∀ i, MS (mm A (T i)) d) : MS A d := by
  apply MS.via_scale
  intro x q h
  apply no_all_left b.free
  intro i
  have r := (f i).stretch_zero h
  rw [← mm_scale_left,sh_mm q (b.finite i)] at r
  exact r

theorem Free.remove_left (b : Free T) (f : ∀ i, MS (mm (T i) A) d) : MS A d := by
  apply MS.via_scale
  intro x q h
  apply no_all_right b.free
  intro i
  have r := (f i).stretch_zero h
  rw [← mm_scale_right,sh_mm (b.finite i) q] at r
  exact r

theorem Free.some_left (b : Free T) (v : MB A) (n : sm A ≠ 0) :
    ∃ i, sm (mm (T i) A) ≠ 0 := by
  by_contra! k
  exact n (no_all_right b.free (fun i => by rw [tops,← sh_mm (b.finite i) v]; exact k i))

theorem Free.some_right (b : Free T) (v : MB A) (n : sm A ≠ 0) :
    ∃ i, sm (mm A (T i)) ≠ 0 := by
  by_contra! k
  exact n (no_all_left b.free (fun i => by rw [tops,← sh_mm v (b.finite i)]; exact k i))

end RingSix
