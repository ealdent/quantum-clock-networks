import Formal.ClockInterveneSwitch

/-! Separate measurements with private, possibly different settings.
The two observers need only compare classical answers. -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate

open scoped Classical
variable {I : Type}

def west (x : Four I) : Duo I := (x.1.1,x.2.1)
def east (x : Four I) : Duo I := (x.1.2,x.2.2)
def joinSites (x y : Duo I) : Four I := ((x.1,y.1),(x.2,y.2))

def localPair (A B : Table (Duo I)) : Table (Four I) := fun x y =>
  A (west x) (west y) * B (east x) (east y)

theorem paired_pos {A B : Table (Duo I)} (a : Positive A) (b : Positive B) :
    Positive (localPair A B) := times_pos (lift_pos a west) (lift_pos b east)

theorem paired_identity : localPair diagOne diagOne = (diagOne : Table (Four I)) := by
  funext i j
  rcases i with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rcases j with ⟨⟨e,f⟩,⟨g,h⟩⟩
  simp [diagOne,localPair,west,east,ite_and]
  split_ifs <;> simp_all

theorem grouping (h : I → ℝ) (x : Four I) :
    law h x = inside h (west x) + inside h (east x) := by
  unfold law inside last first sumLaw west east
  ring

theorem paired_fixed {h : I → ℝ} {A B : Table (Duo I)} (a : Invariant (inside h) A)
    (b : Invariant (inside h) B) : Invariant (law h) (localPair A B) := by
  intro x y k
  rw [grouping,grouping] at k
  by_cases e : inside h (west x) = inside h (west y)
  · have ne : inside h (east x) ≠ inside h (east y) := by simpa [e] using k
    simp [localPair,b _ _ ne]
  simp [localPair,a _ _ e]

structure Query (I : Type) where
  i : I
  j : I
  ne : i ≠ j
  z : ℂ
  unit : z * conj z = 1

def ask (q : Query I) := button q.z (twin q.i) (twin q.j)
def answers (p q : Query I) (r s : Bool) := localPair (ask p r) (ask q s)

theorem ask_pos [Fintype I] (p : Query I) (r : Bool) : Positive (ask p r) :=
  button_pos p.unit (fun k => p.ne (congrArg Prod.fst k)) r

theorem ask_fixed (h : I → ℝ) (p : Query I) (r : Bool) :
    Invariant (inside h) (ask p r) := button_fixed (by simp [inside,twin]) _ _

theorem private_tests [Fintype I] (h : I → ℝ) (p q : Query I) :
    (∀ r s, Positive (answers p q r s) ∧ Invariant (law h) (answers p q r s)) ∧
    answers p q false false + answers p q false true +
      (answers p q true false + answers p q true true) = diagOne := by
  refine ⟨fun r s => ⟨paired_pos (ask_pos p r) (ask_pos q s),
    paired_fixed (ask_fixed h p r) (ask_fixed h q s)⟩,?_⟩
  rw [← paired_identity]
  funext i j
  simp only [answers,localPair,Pi.add_apply,ask]
  rw [← button_complete p.z (twin p.i) (twin p.j),← button_complete q.z (twin q.i) (twin q.j)]
  ring

theorem on_site (i j : Duo I) (x : Four I) :
    west x = i ∧ east x = j ↔ x = joinSites i j := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  rcases x with ⟨⟨u,v⟩,⟨w,z⟩⟩
  simp [west,east,joinSites]
  tauto

theorem pair_blade (i j k l : Duo I) :
    localPair (blade i j) (blade k l) = blade (joinSites i k) (joinSites j l) := by
  funext x y
  simp only [localPair,blade,← on_site]
  split_ifs <;> first | rfl | simp_all

theorem read_entry [Fintype I] (ρ : Table (Four I)) (i j : Four I) :
    weight ρ (blade i j) = ρ j i := by
  simp [weight,blade,ite_and,mul_ite]

theorem populations {X : Type} [Fintype X] (H : X → ℝ) :
    (∀ i, Positive (blade i i) ∧ Invariant H (blade i i)) ∧
    (∑ i : X, blade i i) = diagOne := by
  classical
  constructor
  · intro i
    constructor
    · refine ⟨Unit,inferInstance,fun x _ => diagOne x i,?_⟩
      intro x y
      by_cases a : x = i <;> by_cases b : y = i <;> simp [blade,diagOne,a,b]
    intro x y k
    by_cases a : x = i ∧ y = i
    · exact (k (congrArg _ (a.1.trans a.2.symm))).elim
    exact if_neg a
  funext x y
  simp [sum_apply,blade,diagOne,ite_and,eq_comm]

theorem population_mass [Fintype I] (ρ : Table (Four I)) :
    (∑ i, (weight ρ (localPair (blade (twin i) (twin i)) (blade (twin i) (twin i)))).re)
      = mass screen ρ := by
  simp only [pair_blade,read_entry,mass]
  rfl

end ClockNetwork.Intervene.Carrier
