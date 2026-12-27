import Mathlib.Order.Filter.FilterProduct
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp

/-!
A fixed ultrafilter on the naturals allows finitely many comparisons of
scales and limit operations without naming a new subsequence each time.
All estimates refer to complex amplitudes. Division by a scale requires
a proof that the scale is nonzero.
-/
noncomputable section
namespace RingSix
open Filter Topology

abbrev along := (hyperfilter ℕ : Filter ℕ)
abbrev K := Germ (hyperfilter ℕ : Filter ℕ) ℂ

def Lim (x : K) (a : ℂ) := x.Tendsto (𝓝 a)
def Bdd (x : K) := ∃ a, Lim x a
def Tiny (x : K) := Lim x 0
def Strong (x : K) := ∃ a, Lim x a ∧ a ≠ 0
def Below (x y : K) := ∃ z, Bdd z ∧ x = y*z
def Same (x y : K) := ∃ z, Strong z ∧ x = y*z
scoped infix:50 " ≼ₛ " => RingSix.Below
scoped infix:50 " ≍ₛ " => RingSix.Same

variable {x y z w : K} {a b : ℂ}

theorem lim_seq {f : ℕ → ℂ} : Lim (↑f : K) a ↔ Tendsto f along (𝓝 a) := Germ.coe_tendsto

theorem lim_const (a : ℂ) : Lim (Germ.const a) a := lim_seq.mpr tendsto_const_nhds

theorem lim_zero : Lim 0 0 := lim_const 0
theorem lim_one : Lim 1 1 := lim_const 1

theorem Lim.unique (p : Lim x a) (q : Lim x b) : a = b := by
  induction x using Germ.inductionOn with
  | h f => exact tendsto_nhds_unique (lim_seq.mp p) (lim_seq.mp q)

theorem Lim.add (p : Lim x a) (q : Lim y b) : Lim (x+y) (a+b) := by
  induction x,y using Germ.inductionOn₂ with
  | h f g => exact lim_seq.mpr ((lim_seq.mp p).add (lim_seq.mp q))

theorem Lim.sub (p : Lim x a) (q : Lim y b) : Lim (x-y) (a-b) := by
  induction x,y using Germ.inductionOn₂ with
  | h f g => exact lim_seq.mpr ((lim_seq.mp p).sub (lim_seq.mp q))

theorem Lim.mul (p : Lim x a) (q : Lim y b) : Lim (x*y) (a*b) := by
  induction x,y using Germ.inductionOn₂ with
  | h f g => exact lim_seq.mpr ((lim_seq.mp p).mul (lim_seq.mp q))

theorem Lim.inv (p : Lim x a) (ha : a ≠ 0) : Lim x⁻¹ a⁻¹ := by
  induction x using Germ.inductionOn with
  | h f => exact lim_seq.mpr ((lim_seq.mp p).inv₀ ha)

theorem Lim.div (p : Lim x a) (q : Lim y b) (hb : b ≠ 0) : Lim (x/y) (a/b) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact p.mul (q.inv hb)

theorem Lim.bdd (p : Lim x a) : Bdd x := ⟨_,p⟩
theorem Lim.strong (p : Lim x a) (ha : a ≠ 0) : Strong x := ⟨_,p,ha⟩

theorem Bdd.of_bound {f : ℕ → ℂ} {c : ℝ} (h : ∀ᶠ n in along, ‖f n‖ ≤ c) :
    Bdd (↑f : K) := by
  have d : (↑((hyperfilter ℕ).map f) : Filter ℂ) ≤ 𝓟 (Metric.closedBall 0 c) := by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    simpa [Set.preimage,Metric.mem_closedBall,Filter.Eventually,along] using h
  obtain ⟨a,_,e⟩ := (isCompact_closedBall (0:ℂ) c).ultrafilter_le_nhds _ d
  rw [Ultrafilter.coe_map] at e
  exact ⟨a,lim_seq.mpr e⟩

theorem bdd_or_inv (x : K) : Bdd x ∨ Bdd x⁻¹ := by
  induction x using Germ.inductionOn with
  | h f =>
    have q : ∀ᶠ n in along, ‖f n‖ ≤ 1 ∨ ‖(f n)⁻¹‖ ≤ 1 :=
      Eventually.of_forall fun n => or_iff_not_imp_left.mpr fun h => by
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ (not_le.mp h).le
    exact (Ultrafilter.eventually_or.mp q).imp Bdd.of_bound
      (fun h => Bdd.of_bound (f := fun n => (f n)⁻¹) h)

theorem bdd_zero : Bdd 0 := lim_zero.bdd
theorem bdd_one : Bdd 1 := lim_one.bdd
theorem tiny_zero : Tiny 0 := lim_zero
theorem strong_one : Strong 1 := lim_one.strong one_ne_zero

theorem Tiny.bdd (p : Tiny x) : Bdd x := ⟨_,p⟩
theorem Strong.bdd (p : Strong x) : Bdd x := ⟨_,p.choose_spec.1⟩
theorem Strong.not_tiny (p : Strong x) (q : Tiny x) : False :=
  p.choose_spec.2 (p.choose_spec.1.unique q)
theorem Strong.ne (p : Strong x) : x ≠ 0 := fun h => p.not_tiny (h ▸ tiny_zero)
theorem Bdd.cases (p : Bdd x) : Tiny x ∨ Strong x := by
  obtain ⟨a,h⟩ := p
  by_cases e : a = 0
  · subst a; exact .inl h
  · exact .inr (h.strong e)

theorem Bdd.add (p : Bdd x) (q : Bdd y) : Bdd (x+y) := (p.choose_spec.add q.choose_spec).bdd
theorem Bdd.sub (p : Bdd x) (q : Bdd y) : Bdd (x-y) := (p.choose_spec.sub q.choose_spec).bdd
theorem Bdd.neg (p : Bdd x) : Bdd (-x) := by simpa using bdd_zero.sub p
theorem Bdd.mul (p : Bdd x) (q : Bdd y) : Bdd (x*y) := (p.choose_spec.mul q.choose_spec).bdd
theorem Strong.inv (p : Strong x) : Strong x⁻¹ :=
  (p.choose_spec.1.inv p.choose_spec.2).strong (inv_ne_zero p.choose_spec.2)
theorem Bdd.div (p : Bdd x) (q : Strong y) : Bdd (x/y) := by
  rw [div_eq_mul_inv]; exact p.mul q.inv.bdd
theorem Strong.mul (p : Strong x) (q : Strong y) : Strong (x*y) :=
  (p.choose_spec.1.mul q.choose_spec.1).strong (mul_ne_zero p.choose_spec.2 q.choose_spec.2)
theorem Strong.div (p : Strong x) (q : Strong y) : Strong (x/y) := by
  rw [div_eq_mul_inv]; exact p.mul q.inv
theorem Tiny.add (p : Tiny x) (q : Tiny y) : Tiny (x+y) := by
  simpa [Tiny] using Lim.add p q
theorem Tiny.sub (p : Tiny x) (q : Tiny y) : Tiny (x-y) := by
  simpa [Tiny] using Lim.sub p q
theorem Tiny.neg (p : Tiny x) : Tiny (-x) := by simpa using tiny_zero.sub p
theorem Tiny.mul (p : Tiny x) (q : Bdd y) : Tiny (x*y) := by simpa [Tiny] using Lim.mul p q.choose_spec
theorem Bdd.mul_tiny (p : Bdd x) (q : Tiny y) : Tiny (x*y) := by rw [mul_comm]; exact q.mul p
theorem Tiny.div (p : Tiny x) (q : Strong y) : Tiny (x/y) := by
  rw [div_eq_mul_inv]; exact p.mul q.inv.bdd
theorem Strong.sub (p : Strong x) (q : Tiny y) : Strong (x-y) := by
  obtain ⟨a,h,ha⟩ := p
  exact ⟨a,by simpa using h.sub q,ha⟩
theorem Strong.add (p : Strong x) (q : Tiny y) : Strong (x+y) := by
  obtain ⟨a,h,ha⟩ := p
  exact ⟨a,by simpa using h.add q,ha⟩
theorem Strong.neg (p : Strong x) : Strong (-x) := by
  obtain ⟨a,h,ha⟩ := p
  exact ⟨-a,by simpa using lim_zero.sub h,neg_ne_zero.mpr ha⟩
theorem Strong.of_mul (p : Strong (x*y)) (q : Bdd x) (r : Bdd y) : Strong x ∧ Strong y := by
  exact ⟨q.cases.resolve_left (fun h => p.not_tiny (h.mul r)),
    r.cases.resolve_left (fun h => p.not_tiny (q.mul_tiny h))⟩

theorem below_refl (x : K) : x ≼ₛ x := ⟨1,bdd_one,(mul_one _).symm⟩
theorem same_refl (x : K) : x ≍ₛ x := ⟨1,strong_one,(mul_one _).symm⟩
theorem below_zero (x : K) : 0 ≼ₛ x := ⟨0,bdd_zero,(mul_zero _).symm⟩

theorem Bdd.one (h : Bdd x) : x ≼ₛ 1 := ⟨_,h,(one_mul _).symm⟩
theorem Strong.one (h : Strong x) : x ≍ₛ 1 := ⟨_,h,(one_mul _).symm⟩

theorem Same.symm (h : x ≍ₛ y) : y ≍ₛ x := by
  obtain ⟨u,p,rfl⟩ := h
  exact ⟨_,p.inv,by rw [mul_inv_cancel_right₀ p.ne]⟩

theorem Same.low (h : x ≍ₛ y) : x ≼ₛ y := ⟨_,h.choose_spec.1.bdd,h.choose_spec.2⟩
theorem Same.high (h : x ≍ₛ y) : y ≼ₛ x := h.symm.low

theorem Below.trans (p : x ≼ₛ y) (q : y ≼ₛ z) : x ≼ₛ z := by
  obtain ⟨a,ha,rfl⟩ := p
  obtain ⟨b,hb,rfl⟩ := q
  exact ⟨_,hb.mul ha,mul_assoc _ _ _⟩

theorem Below.mul (p : x ≼ₛ y) (q : z ≼ₛ w) : x*z ≼ₛ y*w := by
  obtain ⟨a,ha,rfl⟩ := p
  obtain ⟨b,hb,rfl⟩ := q
  exact ⟨_,ha.mul hb,mul_mul_mul_comm _ _ _ _⟩

theorem Below.right (p : x ≼ₛ y) (q : Bdd z) : x*z ≼ₛ y := by simpa using p.mul q.one
theorem Below.left (p : x ≼ₛ y) (q : Bdd z) : z*x ≼ₛ y := by rw [mul_comm]; exact p.right q
theorem Below.scale (p : x ≼ₛ y) (z : K) : x*z ≼ₛ y*z := p.mul (below_refl _)
theorem Below.cancel (p : x*z ≼ₛ y*z) (q : z ≠ 0) : x ≼ₛ y := by
  obtain ⟨a,ha,h⟩ := p
  exact ⟨_,ha,mul_right_cancel₀ q (h.trans (mul_right_comm _ _ _))⟩

theorem Below.add (p : x ≼ₛ z) (q : y ≼ₛ z) : x+y ≼ₛ z := by
  obtain ⟨a,ha,rfl⟩ := p
  obtain ⟨b,hb,rfl⟩ := q
  exact ⟨_,ha.add hb,(mul_add _ _ _).symm⟩

theorem Below.sub (p : x ≼ₛ z) (q : y ≼ₛ z) : x-y ≼ₛ z := by
  obtain ⟨a,ha,rfl⟩ := p
  obtain ⟨b,hb,rfl⟩ := q
  exact ⟨_,ha.sub hb,(mul_sub _ _ _).symm⟩

theorem Below.neg (p : x ≼ₛ y) : -x ≼ₛ y := by simpa using (below_zero _).sub p
theorem Below.bdd (p : x ≼ₛ y) (q : Bdd y) : Bdd x := by
  obtain ⟨a,ha,rfl⟩ := p
  exact q.mul ha
theorem Below.tiny (p : x ≼ₛ y) (q : Tiny y) : Tiny x := by
  obtain ⟨a,ha,rfl⟩ := p
  exact q.mul ha
theorem Below.div (p : x ≼ₛ y) : Bdd (x/y) := by
  obtain ⟨a,ha,rfl⟩ := p
  by_cases hy : y = 0
  · simpa [hy] using bdd_zero
  · rwa [mul_div_cancel_left₀ _ hy]
theorem Below.nz (p : x ≼ₛ y) (hx : x ≠ 0) : y ≠ 0 := by
  obtain ⟨a,_,h⟩ := p
  rintro rfl
  exact hx (by simpa using h)
theorem Below.strong (p : x ≼ₛ y) (hx : Strong x) (hy : Bdd y) : Strong y :=
  hy.cases.resolve_left fun h => hx.not_tiny (p.tiny h)
theorem Below.same (p : x ≼ₛ y) (q : y ≼ₛ x) : x ≍ₛ y := by
  by_cases hy : y = 0
  · subst y
    obtain ⟨a,_,rfl⟩ := p
    rw [zero_mul]
    exact same_refl _
  obtain ⟨a,ha,rfl⟩ := p
  obtain ⟨b,hb,h⟩ := q
  have u : a*b = 1 := mul_left_cancel₀ hy (by rw [← mul_assoc,← h,mul_one])
  exact ⟨a,(Strong.of_mul (by rw [u]; exact strong_one) ha hb).1,rfl⟩

theorem below_of_div (p : Bdd (x/y)) (hy : y ≠ 0) : x ≼ₛ y :=
  ⟨_,p,(mul_div_cancel₀ _ hy).symm⟩

theorem below_total (x y : K) : x ≼ₛ y ∨ y ≼ₛ x := by
  by_cases a : x = 0
  · exact .inl (a.symm ▸ below_zero _)
  by_cases b : y = 0
  · exact .inr (b.symm ▸ below_zero _)
  exact (bdd_or_inv (x/y)).imp (fun h => below_of_div h b)
    (fun h => below_of_div (by rwa [inv_div] at h) a)

theorem Same.trans (p : x ≍ₛ y) (q : y ≍ₛ z) : x ≍ₛ z :=
  (p.low.trans q.low).same (q.high.trans p.high)
theorem Same.mul (p : x ≍ₛ y) (q : z ≍ₛ w) : x*z ≍ₛ y*w :=
  (p.low.mul q.low).same (p.high.mul q.high)
theorem Same.scale (p : x ≍ₛ y) (z : K) : x*z ≍ₛ y*z := p.mul (same_refl _)
theorem Same.right (p : x ≍ₛ y) (q : Strong z) : x*z ≍ₛ y := by simpa using p.mul q.one
theorem Same.left (p : x ≍ₛ y) (q : Strong z) : z*x ≍ₛ y := by rw [mul_comm]; exact p.right q
theorem Same.ne (p : x ≍ₛ y) (q : y ≠ 0) : x ≠ 0 := p.high.nz q
theorem Same.bdd (p : x ≍ₛ y) (q : Bdd y) : Bdd x := p.low.bdd q
theorem Same.tiny (p : x ≍ₛ y) (q : Tiny y) : Tiny x := p.low.tiny q
theorem Same.strong (p : x ≍ₛ y) (q : Strong y) : Strong x := p.high.strong q (p.bdd q.bdd)
theorem Same.div (p : x ≍ₛ y) (hy : y ≠ 0) : Strong (x/y) := by
  obtain ⟨a,h,rfl⟩ := p
  rwa [mul_div_cancel_left₀ _ hy]

theorem Below.split (p : x ≼ₛ y+z) : x ≼ₛ y ∨ x ≼ₛ z := by
  rcases below_total y z with h|h
  · exact .inr (p.trans (h.add (below_refl _)))
  · exact .inl (p.trans ((below_refl _).add h))

theorem Below.sum {I : Type*} {s : Finset I} {f : I → K}
    (h : ∀ i ∈ s, f i ≼ₛ x) : (∑ i ∈ s, f i) ≼ₛ x := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact below_zero _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem Bdd.sum {I : Type*} {s : Finset I} {f : I → K}
    (h : ∀ i ∈ s, Bdd (f i)) : Bdd (∑ i ∈ s, f i) :=
  (Below.sum (fun i hi => (h i hi).one)).bdd bdd_one

theorem scale_pick {I : Type*} [Finite I] [Nonempty I] (f : I → K) :
    ∃ i, ∀ j, f j ≼ₛ f i := by
  classical
  haveI := Fintype.ofFinite I
  suffices ∀ s : Finset I, s.Nonempty → ∃ i, ∀ j ∈ s, f j ≼ₛ f i by
    obtain ⟨i,h⟩ := this Finset.univ Finset.univ_nonempty
    exact ⟨i,fun j => h j (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    intro _
    by_cases h : s.Nonempty
    · obtain ⟨i,p⟩ := ih h
      rcases below_total (f a) (f i) with d|d
      · exact ⟨i,fun j hj => (Finset.mem_insert.mp hj).elim (fun e => e.symm ▸ d) (p j)⟩
      · exact ⟨a,fun j hj => (Finset.mem_insert.mp hj).elim (fun e => e.symm ▸ below_refl _)
          (fun v => (p j v).trans d)⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact ⟨a,by simpa using below_refl (f a)⟩

end RingSix
