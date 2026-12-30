import ModularTime.LocalMotion

namespace ModularTime.Epoch
open Set
noncomputable section

open Function Equiv Filter Topology Ruler
variable {X : Type*} [MetricSpace X] {f : ℝ → X} {H : Subgroup (Perm X)}
  {r : ℝ} {u : Perm X}

structure Adjacent (f : ℝ → X) (u : Perm X) : Prop where
  cont : Continuous f
  inject : InjOn f (Icc 0 1)
  shift : u (f 0) = f 1
  joint : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, u (f s) = f t → s = 0 ∧ t = 1

variable {a b : ℝ} {v : Perm X} {α β : ℝ → ℝ}

theorem adjacent (c : Continuous f) (i : InjOn f (Icc (-1) 1))
    (r1 : r ≤ 1) (l : a < b) (ha : a ∈ Icc 0 r) (hb : b ∈ Icc 0 r)
    (m : Alignment f r a u α) (n : Alignment f r b v β)
    (same : (StrictMonoOn α (Icc 0 r) ∧ StrictMonoOn β (Icc 0 r)) ∨
      (StrictAntiOn α (Icc 0 r) ∧ StrictAntiOn β (Icc 0 r))) :
    Adjacent (f ∘ stretch a b) (v⁻¹ * u) := by
  have sub := Icc_subset_Icc ha.1 hb.2
  have big := Icc_subset_Icc (show (-1:ℝ) ≤ 0 by norm_num) r1
  have inj : Injective (stretch a b) := by
    intro x y e
    unfold stretch at e
    exact mul_right_cancel₀ (sub_ne_zero.mpr l.ne') (add_left_cancel e)
  have endpoints : stretch a b 0 = a ∧ stretch a b 1 = b := by simp [stretch]
  constructor
  · exact c.comp (by unfold stretch;fun_prop)
  · intro s hs t ht k
    exact inj (i (big (sub (stretch_between l.le hs).1))
      (big (sub (stretch_between l.le ht).1)) k)
  · simp only [comp_apply,endpoints.1,endpoints.2,Perm.mul_apply,m.base,← n.base,
      Perm.inv_apply_self]
  intro s hs t ht e
  let x := stretch a b s
  let y := stretch a b t
  have hx : x ∈ Icc a b := (stretch_between l.le hs).1
  have hy : y ∈ Icc a b := (stretch_between l.le ht).1
  have h : u (f x) = v (f y) := by
    have q := congrArg v e
    simp only [Perm.mul_apply,Perm.apply_inv_self,comp_apply] at q
    exact q
  have w := m.view x (sub hx)
  have z := n.view y (sub hy)
  have d : α x = β y := i w.1 z.1 (w.2.trans (h.trans z.2.symm))
  have j : x = a ∧ y = b := by
    rcases same with ⟨m₁,n₁⟩|⟨m₁,n₁⟩
    · have g := m₁.monotoneOn ha (sub hx) hx.1
      have k := n₁.monotoneOn (sub hy) hb hy.2
      rw [m.zero] at g
      rw [n.zero] at k
      exact ⟨m₁.injOn (sub hx) ha (by linarith [m.zero]),
        n₁.injOn (sub hy) hb (by linarith [n.zero])⟩
    have g := m₁.antitoneOn ha (sub hx) hx.1
    have k := n₁.antitoneOn (sub hy) hb hy.2
    rw [m.zero] at g
    rw [n.zero] at k
    exact ⟨m₁.injOn (sub hx) ha (by linarith [m.zero]),
      n₁.injOn (sub hy) hb (by linarith [n.zero])⟩
  exact ⟨inj (j.1.trans endpoints.1.symm),inj (j.2.trans endpoints.2.symm)⟩

theorem one_step (c : Continuous f) (i : InjOn f (Icc (-1) 1))
    (nf : NoFork X) (p : Homogeneous H) :
    ∃ g : ℝ → X, ∃ w ∈ H, Adjacent g w := by
  obtain ⟨q,l,r,k⟩ := alignments c i nf p
  have go {x y : ℝ} {u v : Perm X} {α β : ℝ → ℝ}
      (xy : x < y) (hx : x ∈ Icc 0 q) (hy : y ∈ Icc 0 q)
      (hu : u ∈ H) (hv : v ∈ H) (m : Alignment f q x u α) (n : Alignment f q y v β)
      (same : (StrictMonoOn α (Icc 0 q) ∧ StrictMonoOn β (Icc 0 q)) ∨
        (StrictAntiOn α (Icc 0 q) ∧ StrictAntiOn β (Icc 0 q))) :
      ∃ g : ℝ → X, ∃ w ∈ H, Adjacent g w :=
    ⟨_,_,H.mul_mem (H.inv_mem hv) hu,adjacent c i r xy hx hy m n same⟩
  have x : (0:ℝ) ∈ Icc 0 q := ⟨le_rfl,l.le⟩
  have y : q/2 ∈ Icc 0 q := ⟨(half_pos l).le,(half_lt_self l).le⟩
  have z : q ∈ Icc 0 q := ⟨l.le,le_rfl⟩
  obtain ⟨a,ha,α,u⟩ := k _ x
  obtain ⟨b,hb,β,v⟩ := k _ y
  obtain ⟨d,hd,δ,w⟩ := k _ z
  have ab := go (half_pos l) x y ha hb u v
  have ad := go l x z ha hd u w
  have bd := go (half_lt_self l) y z hb hd v w
  rcases u.order with m|m <;> rcases v.order with n|n
  · exact ab (Or.inl ⟨m,n⟩)
  · exact w.order.elim (fun e => ad (Or.inl ⟨m,e⟩)) (fun e => bd (Or.inr ⟨n,e⟩))
  · exact w.order.elim (fun e => bd (Or.inl ⟨n,e⟩)) (fun e => ad (Or.inr ⟨m,e⟩))
  exact ab (Or.inr ⟨m,n⟩)
end
end ModularTime.Epoch
