import Formal.ClockAlternatingSumBlock

/-!
Every sum of as many distinct occupied labels as the rank must be unique up to permutation. The state can be any finite density matrix with such an alphabet.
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


theorem lists (h : State ρ) (a : Alphabet F ρ u) (b : ρ.rank = Fintype.card I)
    (m : ¬Can F ρ (Fintype.card I)) (i : Function.Injective A₀) (j : Function.Injective A₁)
    (t : PhaseDrift.frequency (F ∘ u) A₀ = PhaseDrift.frequency (F ∘ u) A₁) :
    Set.range A₀ = Set.range A₁ := by
  have g := full h a m (PhaseDrift.frequency (F ∘ u) A₁)
  obtain ⟨U,V,z⟩ := rank b
  rw [z] at g
  have e : Function.Injective u := fun _ _ f => a.inj (congrArg F f)
  have y := only_one g (closed A₀ t) (closed A₁ rfl) (e.comp i) (e.comp j)
  ext l
  constructor
  · rintro ⟨k,rfl⟩
    obtain ⟨s,v⟩ := (show u (A₀ k) ∈ Set.range (word u A₁) by rw [← y];exact ⟨k,rfl⟩)
    exact ⟨s,e v⟩
  rintro ⟨k,rfl⟩
  obtain ⟨s,v⟩ := (show u (A₁ k) ∈ Set.range (word u A₀) by rw [y];exact ⟨k,rfl⟩)
  exact ⟨s,e v⟩

theorem enumerate (b : P.card = r) (A : Fin d → ℝ) :
    ∃ x : Fin r → Fin d, Function.Injective x ∧ Set.range x = ↑P ∧
      PhaseDrift.frequency A x = ∑ i ∈ P, A i := by
  let g := (Fintype.equivFinOfCardEq ((Fintype.card_coe P).trans b)).symm
  refine ⟨fun k => (g k).val,fun _ _ m => g.injective (Subtype.ext m),?_,?_⟩
  · ext i
    constructor
    · rintro ⟨k,rfl⟩
      exact (g k).property
    exact fun p => ⟨g.symm ⟨i,p⟩,by simp⟩
  exact (g.sum_comp (fun i : P => A i.val)).trans (P.sum_attach A)

theorem subsets (h : State ρ) (a : Alphabet F ρ u) (b : ρ.rank = r)
    (m : ¬Can F ρ r) (i : P.card = r) (j : Q.card = r)
    (t : ∑ k ∈ P, F (u k) = ∑ k ∈ Q, F (u k)) : P = Q := by
  obtain ⟨X,p,c,y⟩ := enumerate i (F ∘ u)
  obtain ⟨Y,q,e,z⟩ := enumerate j (F ∘ u)
  have v := lists h a (b.trans (Fintype.card_fin _).symm)
    (by rwa [Fintype.card_fin]) p q (y.trans (t.trans z.symm))
  exact Finset.coe_injective (c.symm.trans (v.trans e))

end ClockNetwork.AlternatingSum
