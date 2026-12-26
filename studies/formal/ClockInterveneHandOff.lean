import Formal.ClockInterveneDispenser

/-! One prefix at a single total energy and one fixed second
emission produce exactly the total-energy pinching of the independent
source. Every invariant final experiment then has the same statistics. -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate

open scoped Classical
variable {I M : Type} [Fintype I] [Fintype M] {h : I → ℝ} {E : M → ℝ}

namespace Layout
variable (c : Layout h E)

def start (u : Duo I × M) :=
  if u.2 = c.f u.1.1 then wavePair u.1 else 0

theorem initial [Nonempty I] : State (outer c.start) := by
  apply outer_state
  rw [Fintype.sum_prod_type]
  simp [start,ite_mul]
  exact (pair_valid (I := I)).one

omit [Fintype M] in
theorem single_level (x : Duo I × M) (a : c.start x ≠ 0) :
    sumLaw (first h) E x = c.t := by
  by_cases u : x.2 = c.f x.1.1
  · by_cases v : x.1.1 = x.1.2
    · simp only [sumLaw,first,u,← v]
      exact c.fixed _
    simp [start,wavePair,v] at a
  simp [start,u] at a

omit [Fintype M] in
theorem stable : Invariant (sumLaw (first h) E) (outer c.start) := by
  intro x y g
  by_cases a : c.start x = 0
  · simp [outer,a]
  by_cases b : c.start y = 0
  · simp [outer,b]
  exact (g ((c.single_level x a).trans (c.single_level y b).symm)).elim

theorem routed (x y : Four I) :
    emit (outer c.start) c.dispenser x y =
      (wavePair x.1 * conj (wavePair y.1)) *
      (if required h x.1.1 + last h x.2 = required h y.1.1 + last h y.2
        then wavePair x.2 * conj (wavePair y.2) else 0) := by
  unfold emit
  rw [sum_eq_single (c.f x.1.1)]
  · rw [sum_eq_single (c.f y.1.1)]
    · simp only [trace_dump,energy_tag,outer,start,if_true]
    · intro i _ e
      simp [outer,start,e]
    · simp
  · intro i _ e
    simp [outer,start,e]
  · simp

theorem produces : emit (outer c.start) c.dispenser = cut (law h) (freshSource I) := by
  funext x y
  rw [routed]
  by_cases a : x.1.1 = x.1.2
  · by_cases b : y.1.1 = y.1.2
    · have eq (z : Four I) (g : z.1.1 = z.1.2) :
          law h z = required h z.1.1 + last h z.2 := by
        simp only [law,first,sumLaw,required,g]
      simp only [cut,eq x a,eq y b,freshSource,tensor,withProgram,outer,mul_ite,mul_zero]
    simp [cut,freshSource,tensor,withProgram,outer,wavePair,b]
  simp [cut,freshSource,tensor,withProgram,outer,wavePair,a]

theorem every_test {F : Table (Four I)} (s : Invariant (law h) F) :
    weight (emit (outer c.start) c.dispenser) F = weight (freshSource I) F := by
  rw [produces,invariant_read s]

end Layout

/-- The meter can be produced from the carrier with fresh environment.
Only correlations that actually cross the cut count as carried memory. -/
def Possible (h : I → ℝ) (E : M → ℝ) (σ : Table (Four I)) :=
  ∃ (ρ : Table (Duo I × M)), State ρ ∧ Invariant (sumLaw (first h) E) ρ ∧
    ∃ (D : Type) (_ : Fintype D) (V : Send M (Duo I) D) (G : D → ℝ),
      Isometry V ∧ Conserves E (last h) G V ∧ emit ρ V = σ

theorem stationary_output {σ : Table (Four I)} (a : Possible h E σ) :
    State σ ∧ Invariant (law h) σ := by
  obtain ⟨ρ,s,p,D,f,V,G,u,b,rfl⟩ := a
  refine ⟨emit_state s u,?_⟩
  have e := emit_cut (first h) ρ b
  rw [cut_eq p] at e
  exact e.symm ▸ (fixed (law h) (emit ρ V))

theorem equal_scores (h : I → ℝ) :
    mass screen (cut (law h) (freshSource I)) = mass screen (freshSource I) ∧
    bright screen (cut (law h) (freshSource I)) = bright screen (freshSource I) := by
  simp [mass,bright,cut,matched]

variable [Nonempty I]

theorem realizes (e : Function.Injective h) (a : Fits (required h) E) :
    Possible h E (cut (law h) (freshSource I)) := by
  obtain ⟨c⟩ := layout_iff.mp a
  exact ⟨_,c.initial,c.stable,c.Env,inferInstance,c.dispenser,c.power,c.isometry e,
    c.energy,c.produces⟩

theorem possible_iff (e : Function.Injective h) :
    (∃ σ, Possible h E σ ∧
      mass screen σ = mass screen (freshSource I) ∧
      bright screen σ = bright screen (freshSource I)) ↔ Fits (required h) E := by
  constructor
  · rintro ⟨σ,⟨ρ,s,p,D,f,V,_,_,_,rfl⟩,q,a⟩
    exact detects_all s p V q a
  intro a
  exact ⟨_,realizes e a,equal_scores h⟩

theorem canonical (e : Function.Injective h) :
    Possible h (fun i => -required h i) (cut (law h) (freshSource I)) :=
  realizes e ⟨0,fun i => ⟨i,add_neg_cancel _⟩⟩

end ClockNetwork.Intervene.Carrier
