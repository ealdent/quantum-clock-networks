import ModularTime.ChainBond

noncomputable section
namespace ModularTime.Harmonics
open Real Set Filter Topology
open Finset
open scoped ComplexConjugate

/-- After a shared prefix of d bonds, any local coefficient comparison
advances d places in the full (shifted) return series. -/
def Prefix (d : ℕ) (M N f g : Seq) (B u v : ℂ) :=
  ∀ {k : ℕ} {a b : ℂ}, Jet k f g a b →
    Jet (d+k) M N (B*a) (B*(b+(u+v*(f 0+g 0))*a))

variable {d : ℕ} {M N f g x y : Seq} {B u v r D : ℂ}

theorem Prefix.start (a : Returns 1 f M) (b : Returns 1 g N) :
    Prefix 0 M N f g 1 0 1 := by
  intro k p q h
  simpa only [one_mul,zero_add] using a.propagate b h

theorem Prefix.push (w : Prefix d M N f g B u v)
    (h : f 0=r) (e : g 0=r) {l m : Seq} (a : Returns (conj r) x l)
    (b : Returns (conj r) y m)
    (p : ∀ i, f (i+1)=D*l i) (q : ∀ i, g (i+1)=D*m i) :
    Prefix (d+1) M N x y (B*D) (u+2*v*r) (conj r) := by
  intro k i j z
  have alpha := a.propagate b z
  have beta : Jet (k+1) f g (D*i) (D*(j+conj r*(x 0+y 0)*i)) := by
    refine ⟨?_,?_,?_⟩
    · rintro (_|n) l
      · rw [h,e]
      rw [p,q,alpha.eq n (by omega)]
    · rw [p,q,← mul_sub,alpha.lead]
    rw [p,q,← mul_sub,alpha.next]
  have c := w beta
  rw [h,e] at c
  convert c using 1
  · omega
  · ring
  ring

section
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {s : Site V} {t : Site W} {h k : ℂ}

theorem starting (a : s.B s.e=s.e) (b : t.B t.e=t.e) :
    Prefix 0 (fun i => s.walk (i+1)) (fun i => t.walk (i+1)) s.first t.first 1 0 1 :=
  Prefix.start (s.full a) (t.full b)

theorem extend (w : Prefix d M N s.first t.first B u v)
    (a : Bond s r h k) (b : Bond t r h k) :
    Prefix (d+1) M N a.tail.first b.tail.first (B*(h*k)) (u+2*v*r) (conj r) :=
  w.push a.first b.first a.mid_returns b.mid_returns a.first_later b.first_later

theorem terminal (h : s.A s.e=r • s.e) :
    s.first 0=r ∧ s.first 1=0 := by
  have q : s.q (s.A s.e)=r := by rw [h,map_smul,smul_eq_mul,s.unit,mul_one]
  refine ⟨s.constant.trans q,?_⟩
  rw [Site.first,moments,pow_one,s.apply_step,q,h,sub_self,map_zero,map_zero]

end

theorem Prefix.read (w : Prefix d M N f g B u v) :
    M (d+1)-N (d+1)=B*((f 1-g 1)+(u+v*(f 0+g 0))*(f 0-g 0)) := by
  have zz : Jet 0 f g (f 0-g 0) (f 1-g 1) :=
    ⟨fun _ h => (Nat.not_lt_zero _ h).elim,rfl,rfl⟩
  simpa only [Nat.add_zero] using (w zz).next

end ModularTime.Harmonics

