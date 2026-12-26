import Formal.RingSixOpposite

/-!
The four remaining entries are a product plus a term in only one cell.
All factors are linear probes on one local matrix. This makes them
legitimate tests against the whole effect of a measurement.
-/
noncomputable section
namespace RingSix

abbrev Form := M ℂ →ₗ[ℂ] ℂ

def probe (u v : V ℂ) : Form where
  toFun A := dot u (act A v)
  map_add' := by intros; simp only [dot,act,Pi.add_apply]; ring
  map_smul' := by intros; simp only [dot,act,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

def rotv (x : V ℂ) : V ℂ := ![x 1,-x 0]
theorem probe_def (u v : V ℂ) (X : M ℂ) : probe u v X = dot u (act X v) := rfl
theorem perp (x y : V ℂ) : dot (rotv y) x = wedge x y := by simp [dot,rotv,wedge]; ring

/-- A two-by-two subtable, indexed by (j,2) and (i,2), of mixed-block
    responses. The correction is nonzero on the selected row choices. -/
structure Cross (A B C : Triple ℂ) (X : M ℂ) (i j : J) (g b c d f : Form) : Prop where
  order : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
  live : g X*d (B j)*f (C i) ≠ 0
  decomp : ∀ l k Y Z, l ≠ i → k ≠ j → bFits A C l Y → cFits A B k Z → ∀ P,
    tri P Y Z = g P*b Y*c Z + g P*d Y*f Z
  missB : ∀ Y, bFits A C 2 Y → d Y = 0
  missC : ∀ Z, cFits A B 2 Z → f Z = 0

variable {A B C : Triple ℂ} {i j : J} {u v r s : V ℂ} {X : M ℂ}

theorem not_perp {p q x y : V ℂ} (n : q ≠ 0) (z : dot x q = 0)
    (t : dot p y = 0) (a : dot x y ≠ 0) (m : p ≠ 0) : dot p q ≠ 0 := by
  intro w
  rw [dot_comm] at w z
  exact m (wedge_zero (dot_zero w z n) ((dot_comm y p).trans t)
    ((dot_comm y x).trans_ne a))

theorem Opposite.cross (o : Opposite B C i j u v r s)
    (ai : A i = outer u v) (aj : A j = outer r s) (live : tri X (B 2) (C 2) ≠ 0) :
    ∃ g b c d f, Cross A B C X i j g b c d f := by
  let p := act (trn (B i)) v
  let q := act (C j) r
  obtain ⟨t,a,h⟩ := complement o.first
  obtain ⟨w,k,l⟩ := complement o.second
  have m := o.neq
  have step := cross_trace o.first o.second a h k l (Y := B 2) (Z := C 2)
    (o.l.miss 2 m.2.1) (o.h.miss 2 m.2.2) X
  rw [step] at live
  have nt := left_ne_zero_of_mul live
  have np := right_ne_zero_of_mul live
  have d0 := o.f.hit
  have d1 := o.g.hit
  have s0 := o.f.miss i 2 (.inr m.2.1)
  have s1 := o.g.miss 2 j (.inl m.2.2)
  simp only [tri_rank] at d0 d1 s0 s1
  have den : dot p q ≠ 0 := not_perp o.h.hit s1 s0 np o.l.hit
  refine ⟨(dot p q)⁻¹ • probe w t,probe s (rotv p),probe (rotv q) u,probe s q,probe p u,
    o.order,?_,?_,?_,?_⟩
  · simp only [LinearMap.smul_apply,smul_eq_mul,probe_def,transpose s q]
    rw [dot_comm q]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero den) nt) d1) d0
  · intro l' k' Y Z h₁ h₂ b c P
    have y := o.b_drop (Y := Y) (fun k' => ai ▸ b _ k' m.2.1.symm (.inl h₁))
    have z := o.c_drop (Z := Z) (fun l' => aj ▸ c _ l' m.2.2.symm (.inr h₂))
    rw [cross_trace o.first o.second a h k l y z]
    simp only [LinearMap.smul_apply,smul_eq_mul,probe_def,transpose s (rotv p),transpose s q,perp]
    rw [dot_comm q]
    field_simp
    linear_combination dot w (act P t) * (dot_wedge (act (trn Y) s) p (act Z u) q)
  · intro Y b
    have z := b j j m.2.2.symm (.inl m.2.2)
    rw [aj,tri_rank] at z
    rw [probe_def,transpose,dot_comm]
    exact z
  intro Z e
  have z := e i i m.2.1.symm (.inr m.2.1)
  rw [ai,tri_rank] at z
  exact z

theorem Pattern.cross {e : K} {U V W : Triple K} (h : Pattern e U V W) (m : MS (U 2) e) :
    ∃ i j g b c d f, Cross (tops U) (tops V) (tops W) (sm (e⁻¹ • U 2)) i j g b c d f := by
  obtain ⟨_,n⟩ := h.scaled m
  have b := h.rot.ind (fun z => n (by rw [z]; simp [tri,pair_eq,mm,trn,act,dot]))
  have c := h.rot.rot.ind (fun z => n (by rw [z]; simp [tri,pair_eq]))
  obtain ⟨i,j,u,v,r,s,o,p,q⟩ := opposite b c (h.pins 0 (by decide)) (h.pins 1 (by decide))
  exact ⟨i,j,o.cross p q n⟩

end RingSix
