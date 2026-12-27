import Formal.ClockInterveneSeal
import Formal.ClockInterveneTwoObservers

/-! An unread energy record at the handoff. Silence of the joint
quarter turn holds even for an arbitrary common decoder of all later
systems. It is enough to record a refinement of memory energy. -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate

open scoped Classical
variable {A B M K F D : Type}

def Resolves (E : M → ℝ) (f : M → K) :=
  ∀ i j, f i = f j → E i = E j

theorem resolved {H : A → ℝ} {E : M → ℝ} {f : M → K} {ρ : Table (A × M)}
    (p : Invariant (sumLaw H E) ρ) (r : Resolves E f) :
    Invariant (fun x => H x.1) (sealed f ρ) := by
  intro x y h
  by_cases k : f x.2 = f y.2
  · have a : sumLaw H E x ≠ sumLaw H E y := by simpa [sumLaw,r _ _ k] using h
    simp [sealed,p _ _ a]
  simp [sealed,k]

theorem arrives [Fintype M] [Fintype F] [Fintype D] {H : A → ℝ} {E : M → ℝ}
    {f : M → K} {ρ : Table (A × M)} (p : Invariant (sumLaw H E) ρ)
    (r : Resolves E f) (τ : Table F) (V : Send (M × F) B D) :
    Invariant (fun x => H x.1) (emit (load (sealed f ρ) τ) V) := by
  intro x y g
  unfold emit
  refine sum_eq_zero fun m _ => sum_eq_zero fun n _ => ?_
  rw [load,resolved p r (x.1,m.1) (y.1,n.1) g,zero_mul,zero_mul]

theorem inert_turn {ρ : Table (Pair × B)}
    (a : Invariant (fun x => energy x.1) ρ) :
    set true true ρ = set false false ρ := by
  rw [both_off]
  funext x y
  by_cases e : energy x.1 = energy y.1
  · rw [PairTest.set,equal_phase _ _ e,phase_unit,one_mul]
  rw [PairTest.set,a x y e,mul_zero]

variable [Fintype M] [Fintype F] [Fintype D]

/-- The two independent switches have no other route to the reader.
The later machine may even include the carrier in its output B. -/
theorem inspected_floor {E : M → ℝ} {f : M → K} {ρ : Table (Pair × M)}
    (p : Invariant (sumLaw energy E) ρ) (r : Resolves E f)
    (τ : Table F) (V : Send (M × F) B D) (read : Table (Pair × B) → ℝ) {ε : ℝ}
    (a : ∀ i j, |rate (set i j target) -
      read (set i j (emit (load (sealed f ρ) τ) V))| ≤ ε) : 1/4 ≤ ε := by
  have x := a false false
  have y := a true true
  rw [target_table] at x y
  exact diagonal_floor (congrArg read (inert_turn (arrives p r τ V)).symm) x y

theorem no_residual {I : Type} [Fintype I] {h : I → ℝ}
    (g : Function.Injective h) {σ : Table (Four I)}
    (z : Invariant (fun x => first h x.1) σ) : bright screen σ = mass screen σ := by
  unfold bright mass
  refine sum_congr rfl fun i _ => sum_eq_single i ?_ (by simp)
  intro j _ e
  rw [z (screen i) (screen j) (fun a => e (required_inj g a.symm)),zero_re]

theorem any_size {I : Type} [Fintype I] {h : I → ℝ} (g : Function.Injective h)
    {E : M → ℝ} {f : M → K} {ρ : Table (Duo I × M)}
    (p : Invariant (sumLaw (first h) E) ρ) (r : Resolves E f)
    (τ : Table F) (V : Send (M × F) (Duo I) D) :
    bright screen (emit (load (sealed f ρ) τ) V) =
      mass screen (emit (load (sealed f ρ) τ) V) :=
  no_residual g (arrives p r τ V)

theorem unchanged_population {I : Type} [Fintype I] {h : I → ℝ}
    {E : M → ℝ} {ρ : Table (Duo I × M)}
    (p : Invariant (sumLaw (first h) E) ρ)
    (τ : Table F) (V : Send (M × F) (Duo I) D) :
    mass screen (emit (load (sealed E ρ) τ) V) =
      mass screen (emit (load ρ τ) V) := by
  rw [recorded_full p]
  simp [mass,clocksOnly,cut]

end ClockNetwork.Intervene.Carrier
