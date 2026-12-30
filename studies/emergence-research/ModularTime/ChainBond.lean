import ModularTime.ChainSite

noncomputable section
namespace ModularTime.Harmonics
open Real Set Filter Topology
open Finset
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

variable {s : Site V} {r l v : ℂ}

/-- The local two-site equations. They are column and row identities
for a bond with reflection r and product of transmissions l*v. -/
structure Bond (s : Site V) (r l v : ℂ) where
  h : V
  b : V →ₗ[ℂ] ℂ
  member : h ∈ s.D
  orth : s.q h=0
  rev : b s.e=0
  unit : b h=1
  left : s.A s.e=r • s.e + l • h
  right : s.A h=v • s.e + conj r • h
  row : ∀ x, s.q (s.A x) = r*s.q x+v*b x
  col : ∀ x, b (s.A x) = l*s.q x+conj r*b x

namespace Bond
variable (a : Bond s r l v)

/-- Delete the previous site and exchange the two half steps. -/
def tail : Site V where
  A := s.B
  B := s.A
  e := a.h
  q := a.b
  unit := a.unit
  D := s.D ⊓ LinearMap.ker s.q
  active := ⟨a.member,a.orth⟩
  forward x hx := by
    have t := s.backward x hx.1 hx.2
    exact ⟨t.1,t.2⟩
  backward x hx bx := by
    have ex : s.q x=0 := hx.2
    exact ⟨⟨s.forward x hx.1,show s.q (s.A x)=0 by simp [a.row,ex,bx]⟩,
      by simp [a.col,ex,bx]⟩

include a in
theorem first : s.first 0 = r := by
  rw [s.constant,a.row,s.unit,a.rev,mul_one,mul_zero,add_zero]

def excursion : ℕ → V
  | 0 => a.h
  | n+1 => s.A (s.B (excursion n)) - s.q (s.A (s.B (excursion n))) • s.e

theorem active (n : ℕ) : a.excursion n ∈ s.D ∧ s.q (a.excursion n)=0 := by
  induction n with
  | zero => exact ⟨a.member,a.orth⟩
  | succ n ih =>
    have h := s.backward _ ih.1 ih.2
    rw [excursion]
    exact ⟨s.D.sub_mem (s.forward _ h.1) (s.D.smul_mem _ s.active),
      by rw [map_sub,map_smul,smul_eq_mul,s.unit,mul_one,sub_self]⟩

theorem prior (n : ℕ) : s.q (s.B (a.excursion n))=0 :=
  (s.backward _ (a.active n).1 (a.active n).2).2

theorem next (n : ℕ) : a.excursion (n+1) =
    a.tail.step (a.excursion n)+conj r • (a.b.comp s.B) (a.excursion n) • a.h := by
  rw [excursion,a.tail.apply_step]
  change _ = s.A (s.B _ - a.b (s.B _) • a.h)+_
  rw [a.row,a.prior,mul_zero,zero_add,map_sub,map_smul,a.right,LinearMap.comp_apply]
  module

theorem power (n : ℕ) :
    (s.step^(n+1)) s.e = l • s.B (a.excursion n) := by
  induction n with
  | zero =>
    rw [Nat.zero_add,pow_one,s.apply_step,← s.constant,a.first,a.left,
      add_sub_cancel_left,map_smul]
    rfl
  | succ n ih =>
    rw [pow_succ' _ (n+1),Module.End.mul_apply,ih,map_smul,s.apply_step,excursion]

def mid : Seq := fun n => a.b (s.B (a.excursion n))

theorem mid_returns : Returns (conj r) a.tail.first a.mid :=
  renewal _ _ _ _ a.excursion rfl a.next

theorem first_later (n : ℕ) : s.first (n+1) = l*v*a.mid n := by
  rw [Site.first,moments,a.power,map_smul,smul_eq_mul,LinearMap.comp_apply,
    a.row,a.prior,mul_zero,zero_add,mul_assoc]
  rfl

end Bond

end ModularTime.Harmonics

