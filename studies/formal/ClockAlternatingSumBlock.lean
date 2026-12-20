import Formal.ClockAlternatingSumOrder

/-!
Choose any set of occupied labels with different local energies. At a failed budget each fixed-sum block of these labels must admit independent interpolation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.AlternatingSum
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

open SumCapacity (Can Alphabet word)
open GridRadius (Hidden Feasible Best Fits)
attribute [-instance] Fintype.decidablePiFintype
variable {v : Fin d → ℤ} {R D : ℕ} {u : Fin d → Z}
variable {S : Finset (I → Z)} {X Y : I → Z}
variable {P Q : Finset (Fin d)} {U : Matrix Z I ℂ} {V : Matrix I Z ℂ}

variable {A₀ A₁ : I → Fin d}


theorem rank (a : ρ.rank = Fintype.card I) :
    ∃ (U : Matrix Z I ℂ) (V : Matrix I Z ℂ), ρ = U*V := by
  obtain ⟨C,D,p⟩ := SumCapacity.factor ρ
  let e : I ≃ Fin ρ.rank := Fintype.equivFinOfCardEq a.symm
  refine ⟨C.submatrix id e,D.submatrix e id,?_⟩
  ext i j
  have q := congrArg (fun M : Mat Z => M i j) p
  exact q.trans (e.sum_comp (fun k => C i k*D k j)).symm

def block (F : Z → ℝ) (u : Fin d → Z) (I : Type) [Fintype I] (s : ℝ) :=
  univ.filter fun X : I → Z => (∀ k, X k ∈ Set.range u) ∧ PhaseDrift.frequency F X = s

theorem full (h : State ρ) (a : Alphabet F ρ u) (m : ¬Can F ρ (Fintype.card I)) (s : ℝ) :
    Covers (plain ρ I) (block F u I s) := by
  by_contra b
  apply m
  apply (TimeRead.exact h I).mpr
  have q (x) (t : x ∈ block F u I s) := (mem_filter.mp t).2
  apply TimeRead.active (A:=block F u I s) _ _ _ b
  · exact fun x p y l => (q x p).2.trans (q y l).2.symm
  · intro x p k
    obtain ⟨i,e⟩ := (q x p).1 k
    rw [← e]
    exact a.live i
  intro x p y l g
  funext k
  obtain ⟨i,e⟩ := (q x p).1 k
  obtain ⟨j,t⟩ := (q y l).1 k
  rw [← e,← t]
  exact congrArg u (a.inj (show F (u i) = F (u j) by rw [e,t,g]))

theorem closed (X : I → Fin d) (b : PhaseDrift.frequency (F ∘ u) X = s) :
    Closed (block F u I s) (word u X) := by
  intro σ
  refine mem_filter.mpr ⟨mem_univ _,fun k => ⟨X (σ k),rfl⟩,?_⟩
  exact (Equiv.sum_comp σ (fun k => F (u (X k)))).trans b

end ClockNetwork.AlternatingSum
