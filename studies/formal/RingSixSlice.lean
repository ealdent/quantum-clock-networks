import Formal.RingSixBasis

/-!
The matrices at the hub of the path 03,02,24 have four rows and two
columns. Their two-dimensional span persists under any bounded rescaling
of the four outputs, even when the coefficients are not bounded.
-/
noncomputable section
namespace RingSix

abbrev Panel (k : Type*) := H → V k

def pencil {k : Type*} [Field k] (M : H → RingSix.M k) (w : V k) : Panel k :=
  fun h => act (M h) w

def near (Z : Panel K) : Panel ℂ := fun h => sv (Z h)

structure Mark (i : D) (Z : Panel ℂ) (u : V ℂ) : Prop where
  spot : dot (Z (hh i)) u ≠ 0
  dark : ∀ h, h ≠ hh i → dot (Z h) u = 0
  line : ∀ x, dot (Z mid) x = 0 → ∀ h, h ≠ hh i → dot (Z h) x = 0

def Mix (A B C : Panel ℂ) := ∃ a b : ℂ, ∀ h k, a*A h k + b*B h k = C h k

variable {i j : D} {A B C : Panel ℂ} {u v : V ℂ}

theorem hh_ne (p : i ≠ j) : hh i ≠ hh j := fun e => p (congrArg Prod.fst e)

theorem dot_mix {k : Type*} [Field k] {a b : k} {x y z : V k}
    (p : ∀ l, a*x l + b*y l = z l) (t : V k) :
    dot z t = a*dot x t + b*dot y t := by
  rw [show z = comb a x b y from (funext p).symm,dot_comm,dot_comb,dot_comm t,dot_comm t]

theorem Mark.sep (f : Mark i A u) (g : Mark j B v) (ij : i ≠ j)
    {a b : ℂ} (z : ∀ h, a*dot (A h) u + b*dot (B h) u = 0) : a = 0 := by
  have e := z mid
  rw [f.dark _ (mid_ne _),mul_zero,zero_add,mul_eq_zero] at e
  have d := z (hh i)
  have n : b*dot (B (hh i)) u = 0 := mul_eq_zero.mpr
    (e.imp_right fun p => g.line _ p _ (hh_ne ij))
  rw [n,add_zero,mul_eq_zero] at d
  exact d.resolve_right f.spot

theorem Mark.independent (f : Mark i A u) (g : Mark j B v) (ij : i ≠ j)
    {a b : ℂ} (z : ∀ h k, a*A h k+b*B h k=0) : a = 0 ∧ b = 0 := by
  have d (h) (x : V ℂ) : a*dot (A h) x + b*dot (B h) x = 0 := by
    rw [← dot_mix (z := 0) (z h)]
    simp [dot]
  exact ⟨f.sep g ij (fun h => d h _),g.sep f ij.symm (fun h => by rw [add_comm]; exact d h _)⟩

theorem Mark.visible (f : Mark i A u) (g : Mark j B v) (ij : i ≠ j)
    (m : Mix A B C) (c : C mid ≠ 0) : ∃ h, dot (C h) u ≠ 0 := by
  obtain ⟨a,b,h⟩ := m
  by_contra! z
  have e := f.sep g ij (a := a) (b := b) (fun l => (dot_mix (h l) u).symm.trans (z l))
  subst a
  have k : b ≠ 0 := by
    rintro rfl
    exact c (funext fun l => (h mid l).symm.trans (by simp))
  have d : dot (B (hh j)) u = 0 := by
    have t := z (hh j)
    rw [dot_mix (h _),zero_mul,zero_add,mul_eq_zero] at t
    exact t.resolve_left k
  have n : dot (B mid) u = 0 := by
    have t := z mid
    rw [dot_mix (h _),zero_mul,zero_add,mul_eq_zero] at t
    exact t.resolve_left k
  have un : u ≠ 0 := by rintro rfl; exact f.spot (by simp [dot])
  have zz := dot_zero (z := u) (u := B mid) (v := B (hh j))
    (by rw [dot_comm]; exact n) (by rw [dot_comm]; exact d) un
  have q := wedge_zero zz (by rw [dot_comm]; exact g.dark mid (mid_ne _))
    (by rw [dot_comm]; exact g.spot)
  exact c (funext fun l => (h mid l).symm.trans (by simp [q]))

theorem Mark.force_rank (g : Mark j B v) (ij : i ≠ j)
    (m : Mix A B C) (c : C mid ≠ 0) (small : ∀ h, h ≠ hh i → A h = 0) :
    wedge (C mid) (C (hh j)) ≠ 0 := by
  obtain ⟨a,b,h⟩ := m
  have k : b ≠ 0 := by
    rintro rfl
    apply c
    funext l
    simpa [small mid (mid_ne _)] using (h mid l).symm
  intro z
  apply c
  apply wedge_zero (z := v) z
  · rw [dot_comm,dot_mix (h mid),g.dark _ (mid_ne _),small mid (mid_ne _)]
    simp [dot]
  · rw [dot_comm,dot_mix (h _),small _ (hh_ne ij.symm)]
    simpa [dot] using mul_ne_zero k g.spot

variable {U : H → M K} {x y z : V K}

theorem pencil_combo {r : Type*} [Field r] {U : H → M r} {x y z : V r} {a b c : r} (d : ∀ l, a*x l + b*y l = c*z l) (h : H) (k : D) :
    a*pencil U x h k+b*pencil U y h k=c*pencil U z h k := by
  simp only [pencil,act,dot]
  linear_combination U h k 0 * d 0 + U h k 1 * d 1

theorem pencil_mix (f : Mark i (near (pencil U x)) u) (g : Mark j (near (pencil U y)) v)
    (ij : i ≠ j) (p : ∀ h, VB (pencil U x h)) (q : ∀ h, VB (pencil U y h))
    (r : ∀ h, VB (pencil U z h)) :
    Mix (near (pencil U x)) (near (pencil U y)) (near (pencil U z)) := by
  obtain ⟨a,b,c,ha,hb,hc,alt,d⟩ := normal_three x y z
  have eq (h k) : sh a*near (pencil U x) h k + sh b*near (pencil U y) h k =
      sh c*near (pencil U z) h k := by
    have e := congrArg sh (pencil_combo (U := U) d h k)
    rwa [sh_add (ha.mul (p h k)) (hb.mul (q h k)),sh_mul ha (p h k),
      sh_mul hb (q h k),sh_mul hc (r h k)] at e
  have n : sh c ≠ 0 := by
    intro z
    have e := f.independent g ij (a := sh a) (b := sh b) (fun h k => by rw [eq,z,zero_mul])
    rcases alt with t|t|t
    · exact t.sh e.1
    · exact t.sh e.2
    · exact t.sh z
  refine ⟨sh a/sh c,sh b/sh c,fun h k => ?_⟩
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq,mul_div_cancel_left₀ _ n]

end RingSix
