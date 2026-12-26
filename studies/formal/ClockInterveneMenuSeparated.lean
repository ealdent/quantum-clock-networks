import Formal.ClockInterveneMenuFlag
import Formal.ClockInterveneVisibleModes

/-! Fixed hardware with independent preparation across clocks and meters. The finite agreement test is decisive exactly at the locally visible energy transitions. The same boundary survives classical mixtures with audited records. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Menu
open scoped Classical
variable {A B C D O X : Type}
variable (L : Laws A B C D)

def quiet (S : Table (Lab A B C D)) :=
  ∀ x y, L.clocks (order x).1 ≠ L.clocks (order y).1 → S x y = 0

theorem energies (x : Lab A B C D) :
    sumLaw L.firstSite L.secondSite x = sumLaw L.clocks L.meters (order x) := by
  simp only [Laws.firstSite,Laws.secondSite,Laws.clocks,Laws.meters,sumLaw,order,
    Equiv.coe_fn_mk]
  ring

theorem reorder (S : Table ((A × B) × C × D)) :
    Invariant (sumLaw L.firstSite L.secondSite) (arrange S) ↔
      Invariant (sumLaw L.clocks L.meters) S := by
  constructor
  · intro h i j e
    exact h (order.symm i) (order.symm j) (by simpa only [energies,Equiv.apply_symm_apply])
  intro h i j n
  exact h _ _ (by rwa [energies,energies] at n)

variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]

def separateInputs (S : Table (Lab A B C D)) :=
  ∃ (ρ : Table (A × B)) (τ : Table (C × D)), State ρ ∧ State τ ∧ S = arrange (tensor ρ τ)

theorem product_quiet {S : Table (Lab A B C D)} (u : separateInputs S)
    (v : Invariant (sumLaw L.firstSite L.secondSite) S) : quiet L S := by
  obtain ⟨ρ,τ,r,s,rfl⟩ := u
  have h := (stationary_pair r s ((reorder L _).mp v)).1
  intro x y ne
  simp only [arrange,tensor,withProgram,h _ _ ne,zero_mul]

theorem mixture_quiet {J : Type} [Fintype J] {p : J → ℝ} {G : J → ℝ}
    {ρ : J → Table (A × B)} {τ : J → Table (C × D)}
    (r : ∀ j, State (ρ j)) (s : ∀ j, State (τ j))
    (v : Invariant (sumLaw G (sumLaw L.clocks L.meters))
      (flagged p (fun j => tensor (ρ j) (τ j)))) :
    quiet L (arrange (right (flagged p (fun j => tensor (ρ j) (τ j))))) := by
  intro x y n
  refine sum_eq_zero fun j _ => ?_
  by_cases z : p j = 0
  · simp [flagged,z]
  simp only [flagged,if_true,tensor,withProgram,(exposed r s v j z).1 _ _ n,zero_mul,mul_zero]

variable {ρ : Table (A × B)} {τ : Table (C × D)}

theorem rules_out (r : State ρ) (s : State τ) (w : L.active ρ τ) :
    ¬ fits (quiet L) L.firstSite L.secondSite (arrange (tensor ρ τ)) := by
  rintro ⟨S,t,q,_,z⟩
  obtain ⟨x,y,⟨a,b⟩,n,p,h⟩ := w
  have e := same_block.mp
    (reconstruct (arrange_state (tensor_state r s)) t (necessary z)) x y a b
  rw [q x y n] at e
  exact mul_ne_zero p h e

theorem separated (r : State ρ) (s : State τ) :
    fits separateInputs L.firstSite L.secondSite (arrange (tensor ρ τ)) ↔ ¬ L.active ρ τ := by
  constructor
  · rintro ⟨S,t,q,v,z⟩ w
    exact rules_out L r s w ⟨S,t,product_quiet L q v,v,z⟩
  intro n
  have a := cut_state L.clocks r
  have b := cut_state L.meters s
  refine ⟨_,arrange_state (tensor_state a b),⟨_,_,a,b,rfl⟩,
    (reorder L _).mpr (tensor_fixed (fixed _ _) (fixed _ _)),sufficient (same_block.mpr ?_)⟩
  exact fun _ _ h k => (L.invisible n ⟨h,k⟩).symm

theorem boundary (r : State ρ) (s : State τ)
    (P : Table (Lab A B C D) → Prop)
    (includes : ∀ S, separateInputs S → P S)
    (limits : ∀ S, P S → Invariant (sumLaw L.firstSite L.secondSite) S → quiet L S) :
    fits P L.firstSite L.secondSite (arrange (tensor ρ τ)) ↔ ¬ L.active ρ τ := by
  constructor
  · rintro ⟨S,t,q,v,z⟩ w
    exact rules_out L r s w ⟨S,t,limits S q v,v,z⟩
  intro n
  obtain ⟨S,t,q,v,z⟩ := (separated L r s).mpr n
  exact ⟨S,t,includes S q,v,z⟩

theorem internal_test [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (r : State ρ) (s : State τ)
    {R : Table (Full L.firstSite L.secondSite)}
    (u : State R) (v : right R = arrange (tensor ρ τ)) :
    possible L.firstSite L.secondSite separateInputs R ↔ ¬ L.active ρ τ := by
  rw [complete _ _ _ u,v,separated L r s]

theorem tolerance {R : Table (Lab A B C D)} (r : State ρ) (s : State τ)
    (u : State R) (v : quiet L R) {ε : ℝ}
    (e : within L.firstSite L.secondSite (arrange (tensor ρ τ)) R ε)
    {x y : Lab A B C D} (w : L.transition ρ τ x y) :
    ‖ρ (order x).1 (order y).1‖ * ‖τ (order x).2 (order y).2‖ ≤ 2*ε := by
  have h := entries (arrange_state (tensor_state r s)) u e x y w.1.1 w.1.2
  simpa only [v x y w.2.1,sub_zero,arrange,tensor,withProgram,norm_mul] using h

end Menu

end ClockNetwork.Intervene.Visibility
