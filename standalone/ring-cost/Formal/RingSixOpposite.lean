import Formal.RingSixChoice

/-!
The two isolated slices select opposite bond directions. The restrictions
extend to every row passing the linear tests against the chosen triple on
the other side. This is important for a resolution by many product rows.
-/
noncomputable section
namespace RingSix

structure Opposite (B C : Triple ℂ) (i j : J) (u v r s : V ℂ) : Prop where
  order : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
  b : LinearIndependent ℂ B
  c : LinearIndependent ℂ C
  f : Pin (outer u v) B C i
  g : Pin (outer r s) B C j
  l : Focus (leftEnd B) i v
  h : Focus C j r
  a : act (C i) u ≠ 0
  d : act (leftEnd B j) s ≠ 0

variable {A B C : Triple ℂ} {i j : J} {u v r s : V ℂ}

theorem opposite (b : LinearIndependent ℂ B) (c : LinearIndependent ℂ C)
    (p : Pin (A 0) B C 0) (q : Pin (A 1) B C 1) :
    ∃ i j u v r s, Opposite B C i j u v r s ∧ A i = outer u v ∧ A j = outer r s := by
  obtain ⟨u,v,e,k,w,x⟩ := p.split b c
  obtain ⟨r,s,t,n,y,z⟩ := q.split b c
  rw [e] at p
  rw [t] at q
  rcases k with a|a <;> rcases n with d|d
  · exact False.elim ((by decide : (0:J) ≠ 1) (Solo.unique ⟨v,a⟩ ⟨s,d⟩ (fun m => trn_ne (b.ne_zero m))))
  · exact ⟨0,1,u,v,r,s,⟨.inl ⟨rfl,rfl⟩,b,c,p,q,a,d,x,y⟩,e,t⟩
  · exact ⟨1,0,r,s,u,v,⟨.inr ⟨rfl,rfl⟩,b,c,q,p,d,a,z,w⟩,t,e⟩
  exact False.elim ((by decide : (0:J) ≠ 1) (Solo.unique ⟨u,a⟩ ⟨r,d⟩ c.ne_zero))

theorem two_zero {x y : V ℂ} {T : M ℂ} (p : act T x = 0) (q : act T y = 0)
    (b : wedge x y ≠ 0) : T = 0 := by
  funext k
  by_contra n
  exact b (dot_zero (congrFun p k) (congrFun q k) n)

/-- A test column at the mixed label and the column at the constant
    label already span the full plane. -/
theorem force_zero {x y z w : V ℂ} (n : z ≠ 0) (h : dot w z = 0) (p : dot w y ≠ 0)
    (d : dot x z = 0) (e : dot x y = 0) : x = 0 := by
  by_contra r
  exact n (wedge_zero (dot_zero d e r) h p)

def bFits (A C : Triple ℂ) (l : J) (Y : M ℂ) :=
  ∀ m k, m ≠ 2 → l ≠ m ∨ k ≠ m → tri (A m) Y (C k) = 0
def cFits (A B : Triple ℂ) (k : J) (Z : M ℂ) :=
  ∀ m l, m ≠ 2 → l ≠ m ∨ k ≠ m → tri (A m) (B l) Z = 0

namespace Opposite
variable (o : Opposite B C i j u v r s)
include o

theorem neq : i ≠ j ∧ 2 ≠ i ∧ 2 ≠ j := by
  rcases o.order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem first : wedge v s ≠ 0 := o.l.ind o.d o.neq.1.symm
theorem second : wedge r u ≠ 0 := o.h.ind o.a o.neq.1
theorem b_live : act (leftEnd B 2) s ≠ 0 :=
  fun z => trn_ne (o.b.ne_zero 2) (two_zero (o.l.miss _ o.neq.2.1) z o.first)
theorem c_live : act (C 2) u ≠ 0 :=
  fun z => o.c.ne_zero 2 (two_zero (o.h.miss _ o.neq.2.2) z o.second)

theorem b_drop {Y : M ℂ} (h : ∀ k, tri (outer u v) Y (C k) = 0) : act (trn Y) v = 0 := by
  have z := o.f.miss i 2 (.inr o.neq.2.1)
  have n := o.f.hit
  simp only [tri_rank] at z n h
  exact force_zero o.c_live z n (h 2) (h i)

theorem c_drop {Z : M ℂ} (h : ∀ l, tri (outer r s) (B l) Z = 0) : act Z r = 0 := by
  have z := o.g.miss 2 j (.inl o.neq.2.2)
  have n := o.g.hit
  simp only [tri_rank] at z n h
  rw [dot_comm] at z n
  exact force_zero o.b_live z n (by rw [dot_comm]; exact h 2) (by rw [dot_comm]; exact h j)

end Opposite

theorem complement (p : wedge v s ≠ 0) : ∃ t, dot t v = 0 ∧ dot t s = 1 := by
  refine ⟨stretch (wedge v s)⁻¹ ![-v 1,v 0],?_,?_⟩
  · simp [dot,stretch]; ring
  rw [dot_stretch,show dot ![-v 1,v 0] s = wedge v s by simp [wedge,dot]; ring,inv_mul_cancel₀ p]

theorem line_value {x t : V ℂ} (p : wedge v s ≠ 0) (h : dot x v = 0)
    (a : dot t v = 0) (b : dot t s = 1) (k : D) : x k = dot x s*t k := by
  have g : x-dot x s • t = 0 := by
    by_contra n
    apply p
    apply dot_zero _ _ n
    · simp only [dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at *
      linear_combination h - (x 0*s 0+x 1*s 1)*a
    · simp only [dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at *
      linear_combination -(x 0*s 0+x 1*s 1)*b
  exact sub_eq_zero.mp (congrFun g k)

theorem cross_trace {Y Z : M ℂ} {t w : V ℂ} (p : wedge v s ≠ 0)
    (q : wedge r u ≠ 0) (a : dot t v = 0) (b : dot t s = 1)
    (c : dot w r = 0) (d : dot w u = 1)
    (y : act (trn Y) v = 0) (z : act Z r = 0) (X : M ℂ) :
    tri X Y Z = dot w (act X t) * dot (act (trn Y) s) (act Z u) := by
  have e : mm Y Z = dot (act (trn Y) s) (act Z u) • outer t w := by
    funext k l
    have f (i) : Y k i = dot (trn Y i) s*t k := line_value p (congrFun y i) a b k
    have g (i) : Z i l = dot (Z i) u*w l := line_value q (congrFun z i) c d l
    rw [mm_apply]
    change Y k 0*Z 0 l+Y k 1*Z 1 l = _ * _
    rw [f 0,g 0,f 1,g 1]
    simp only [outer,act,dot]
    ring
  rw [tri_pair,e,pair_comm,pair_scale,pair_outer,mul_comm]

end RingSix
