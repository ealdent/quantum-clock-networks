import Formal.RingSixNormal
import Formal.RingSixSpikes

/-!
Classify the rates possible for three scalar matrix triples on the
alternating triangle. The mixed label at exactly one site must have
all its entries at the ordinary scale or smaller.
-/
noncomputable section
namespace RingSix

def wt (a : K) (i : J) : K := if i = 2 then 1 else a
def resize (a : K) (A : Triple K) : Triple K := fun i => if i = 2 then a⁻¹ • A i else A i

structure Scaled (A : Triple K) (a : K) : Prop where
  bdd : ∀ i, MB (A i)
  ne : a ≠ 0
  size : Bdd a
  bound : MS (A 2) a
  attains : ∃ i j, A 2 i j = a

structure High (A B C : Triple K) : Prop where
  zero : Strong (tri (A 0) (B 0) (C 0))
  one : Strong (tri (A 1) (B 1) (C 1))

structure Rates (A B C : Triple K) (a b c d : K) : Prop where
  top : High A B C
  next : Scaled A a
  after : Scaled B b
  last : Scaled C c
  lim : Bdd d
  nz : d ≠ 0
  tiny : Tiny (a*b*c*d)
  tests : ∀ i j k, ¬exceptions i j k →
    tri (resize a A i) (resize b B j) (resize c C k) ≍ₛ wt a i*wt b j*wt c k*d

variable {A B C : Triple K} {a b c d e : K}

theorem Scaled.up (h : Scaled A a) (i : J) : MB (resize a A i) := by
  unfold resize
  split
  · subst i
    intro j k
    change Bdd (a⁻¹*A 2 j k)
    rw [← div_eq_inv_mul]
    exact (h.bound _ _).div
  exact h.bdd _

theorem Scaled.live (h : Scaled A a) : tops (resize a A) 2 ≠ 0 := by
  obtain ⟨i,j,g⟩ := h.attains
  intro n
  have q := congrFun (congrFun n i) j
  change sh (a⁻¹*A 2 i j) = 0 at q
  rw [g,inv_mul_cancel₀ h.ne,sh_one] at q
  exact one_ne_zero q

theorem choose_scale (h : ∀ i, MB (A i)) (n : A 2 ≠ 0) : ∃ a, Scaled A a := by
  obtain ⟨i,j,p⟩ := maximize (A 2)
  obtain ⟨l,k,t⟩ := ms_nonzero n
  exact ⟨_,h,(p l k).nz t,h _ _ _,p,⟨i,j,rfl⟩⟩

theorem High.rot (h : High A B C) : High B C A :=
  ⟨by rw [← cycle]; exact h.zero,by rw [← cycle]; exact h.one⟩

theorem High.lim (h : High A B C) (u : Scaled A a) (v : Scaled B b) (w : Scaled C c) :
    tri (tops (resize a A) 0) (tops (resize b B) 0) (tops (resize c C) 0) ≠ 0 ∧
    tri (tops (resize a A) 1) (tops (resize b B) 1) (tops (resize c C) 1) ≠ 0 := by
  simp only [tops,← sh_tri (u.up _) (v.up _) (w.up _)]
  exact ⟨h.zero.sh,h.one.sh⟩

theorem wt_bdd (h : Bdd a) (i) : Bdd (wt a i) := by unfold wt; split <;> first | exact bdd_one | exact h

theorem independent3 {A B C : Triple ℂ}
    (u : tri (A 0) (B 0) (C 0) ≠ 0) (v : tri (A 1) (B 1) (C 1) ≠ 0)
    (w : tri (A 1) (B 0) (C 0) = 0) (t : tri (A 0) (B 1) (C 1) = 0) (n : A 2 ≠ 0)
    (alt : (tri (A 2) (B 0) (C 0) = 0 ∧ tri (A 2) (B 1) (C 1) = 0) ∨
      (tri (A 0) (B 2) (C 2) = 0 ∧ tri (A 1) (B 2) (C 2) = 0 ∧ tri (A 2) (B 2) (C 2) ≠ 0)) :
    LinearIndependent ℂ A := by
  apply triple_ind
  intro a b c h
  have q (i) := triple_test h (mm (B i) (C i))
  simp only [← tri_pair] at q
  have x := q 0
  have y := q 1
  rw [w,mul_zero,add_zero] at x
  rw [t,mul_zero,zero_add] at y
  rcases alt with ⟨r,s⟩|⟨r,s,l⟩
  · rw [r,mul_zero,add_zero,mul_eq_zero] at x
    rw [s,mul_zero,add_zero,mul_eq_zero] at y
    have p := x.resolve_right u
    have m := y.resolve_right v
    obtain ⟨i,j,e⟩ := ms_nonzero n
    have k := h i j
    simp only [p,m,zero_mul,zero_add,mul_eq_zero] at k
    exact ⟨p,m,k.resolve_right e⟩
  have j := q 2
  simp only [r,s,mul_zero,zero_add,mul_eq_zero] at j
  have k := j.resolve_right l
  rw [k,zero_mul,add_zero,mul_eq_zero] at x y
  exact ⟨x.resolve_right u,y.resolve_right v,k⟩

namespace Rates
variable (h : Rates A B C a b c d)
include h

theorem rot : Rates B C A b c a d := by
  refine ⟨h.top.rot,h.after,h.last,h.next,h.lim,h.nz,?_,?_⟩
  · convert h.tiny using 1
    ring
  intro i j k n
  rw [← cycle]
  have v : ¬exceptions k i j := by
    rintro ⟨rfl,rfl,m⟩
    exact n ⟨rfl,rfl,m⟩
  convert h.tests k i j v using 1
  ring

theorem third : tri (resize a A 2) (resize b B 2) (resize c C 2) ≍ₛ d := by
  simpa [wt] using h.tests 2 2 2 (by simp [exceptions])

theorem small (i j k) (n : ¬exceptions i j k) (p : Tiny (wt a i * wt b j * wt c k * d)) :
    tri (tops (resize a A) i) (tops (resize b B) j) (tops (resize c C) k) = 0 := by
  rw [tops,tops,tops,← sh_tri (h.next.up _) (h.after.up _) (h.last.up _)]
  exact ((h.tests i j k n).tiny p).sh

theorem third_live (p : Strong d) :
    tri (tops (resize a A) 2) (tops (resize b B) 2) (tops (resize c C) 2) ≠ 0 := by
  rw [tops,tops,tops,← sh_tri (h.next.up _) (h.after.up _) (h.last.up _)]
  exact (h.third.strong p).sh

theorem free : Free (resize a A) := by
  obtain ⟨p,q⟩ := h.top.lim h.next h.after h.last
  refine ⟨h.next.up,independent3 p q (h.small _ _ _ (by unfold exceptions; decide) h.tiny)
    (h.small _ _ _ (by unfold exceptions; decide) h.tiny) h.next.live ?_⟩
  rcases (((h.after.size.mul h.last.size).mul h.lim).cases) with s|s
  · left
    have w : Tiny (1*b*c*d) := by rwa [one_mul]
    exact ⟨h.small _ _ _ (by unfold exceptions; decide) w,h.small _ _ _ (by unfold exceptions; decide) w⟩
  right
  have ta : Tiny a := by
    have t : Tiny (a*(b*c*d)) := by convert h.tiny using 1; ring
    simpa only [mul_inv_cancel_right₀ s.ne] using t.mul s.inv.bdd
  have v := (s.of_mul (h.after.size.mul h.last.size) h.lim).2
  have w : Tiny (a*1*1*d) := by simpa using ta.mul h.lim
  exact ⟨h.small _ _ _ (by unfold exceptions; decide) w,h.small _ _ _ (by unfold exceptions; decide) w,
    h.third_live v⟩

theorem strong : Strong d := by
  apply h.lim.cases.resolve_left
  intro t
  apply Fade.impossible _ h.nz h.third
  refine ⟨t,h.free,h.rot.free,h.rot.rot.free,fun i j k w => ?_⟩
  have n : ¬exceptions i j k := by
    rintro ⟨rfl,rfl,n⟩
    exact n (by tauto)
  exact (h.tests i j k n).low.trans ((below_refl d).left
    (((wt_bdd h.next.size i).mul (wt_bdd h.after.size j)).mul (wt_bdd h.last.size k)))

theorem one_small (v : Tiny b) (w : Tiny c) : False := by
  obtain ⟨p,q⟩ := h.top.lim h.next h.after h.last
  apply no_fiber p q (h.third_live h.strong)
  intro i j k n z
  apply h.small _ _ _ n
  rcases z with z|z
  · rw [show wt b j = b from if_neg z]
    exact (((wt_bdd h.next.size _).mul_tiny v).mul (wt_bdd h.last.size _)).mul h.lim
  · rw [show wt c k = c from if_neg z]
    exact (((wt_bdd h.next.size _).mul (wt_bdd h.after.size _)).mul_tiny w).mul h.lim

theorem unique (s : Tiny a) : Strong b ∧ Strong c :=
  ⟨h.after.size.cases.resolve_left (h.rot.rot.one_small s),
    h.last.size.cases.resolve_left (fun t => h.rot.one_small t s)⟩

end Rates
end RingSix
