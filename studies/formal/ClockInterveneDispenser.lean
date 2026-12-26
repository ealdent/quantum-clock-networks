import Formal.ClockInterveneScreen

/-! Use any reflected copy of the clock-pair energies in the given
memory. The extra flag separates unused degenerate levels so the
second stage is an isometry on the full space, not just the code. -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate Classical

variable {I M : Type} {h : I → ℝ} {E : M → ℝ}

structure Layout (h : I → ℝ) (E : M → ℝ) where
  f : I → M
  t : ℝ
  fixed : ∀ i, required h i + E (f i) = t

theorem layout_iff : Fits (required h) E ↔ Nonempty (Layout h E) := by
  constructor
  · rintro ⟨t,u⟩
    choose f g using u
    exact ⟨⟨f,t,g⟩⟩
  rintro ⟨c⟩
  exact ⟨c.t,fun i => ⟨c.f i,c.fixed i⟩⟩

namespace Layout
variable (c : Layout h E)
def flag (m : M) : Option M := by
  classical
  exact if m ∈ Set.range c.f then none else some m

theorem no_flag (i : I) : c.flag (c.f i) = none :=
  if_pos ⟨i,rfl⟩

theorem faithful (e : Function.Injective h) {m n : M} (a : E m = E n) (b : c.flag m = c.flag n) :
    m = n := by
  classical
  by_cases p : m ∈ Set.range c.f <;> by_cases q : n ∈ Set.range c.f
  · obtain ⟨i,rfl⟩ := p
    obtain ⟨j,rfl⟩ := q
    apply congrArg c.f
    apply required_inj e
    linarith [c.fixed i,c.fixed j]
  all_goals simp [flag,p,q] at b
  exact b

def rest (z : M × Duo I) := (E z.1 - last h z.2,c.flag z.1)
abbrev Env := Set.range c.rest
def dump (m : M) (b : Duo I) : c.Env := ⟨c.rest (m,b),(m,b),rfl⟩
def power (r : c.Env) := r.val.1

theorem unique (e : Function.Injective h) (b : Duo I) (m n : M) :
    c.dump m b = c.dump n b ↔ m = n := by
  constructor
  · intro g
    have a := congrArg Subtype.val g
    simp only [dump,rest,Prod.mk.injEq,sub_left_inj] at a
    exact c.faithful e a.1 a.2
  exact fun g => g ▸ rfl

theorem energy_tag (i j : I) (b b' : Duo I) :
    c.dump (c.f i) b = c.dump (c.f j) b' ↔
      required h i + last h b = required h j + last h b' := by
  rw [Subtype.ext_iff]
  simp only [dump,rest,no_flag,Prod.mk.injEq,and_true]
  constructor <;> intro u <;> linarith [c.fixed i,c.fixed j]

variable [Fintype I]

def dispenser : Send M (Duo I) c.Env := by
  classical
  exact fun m b r => if r = c.dump m b then wavePair b else 0

theorem energy : Conserves E (last h) c.power c.dispenser := by
  intro m b r a
  by_cases u : r = c.dump m b
  · subst r
    simp only [power,dump,rest]
    ring
  exact (a (if_neg u)).elim

variable [Fintype M]

theorem trace_dump (m n : M) (b b' : Duo I) :
    (∑ r, c.dispenser m b r * conj (c.dispenser n b' r)) =
      if c.dump m b = c.dump n b' then wavePair b * conj (wavePair b') else 0 := by
  classical
  rw [sum_eq_single (c.dump m b)]
  · by_cases p : c.dump m b = c.dump n b' <;> simp [dispenser,p]
  · intro r _ u
    simp [dispenser,u]
  · simp

theorem isometry [Nonempty I] (e : Function.Injective h) :
    Isometry c.dispenser := by
  intro m n
  by_cases u : m = n
  · subst n
    simp only [trace_dump,if_true,diagOne]
    exact (pair_valid (I := I)).one
  simp [trace_dump,c.unique e,u,diagOne]
end Layout

end ClockNetwork.Intervene.Carrier
