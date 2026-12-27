import Formal.ClockSumCapacityRank

/-!
Use any alphabet of distinguishable occupied energies. Too many words in one sum class force an exact sign reader, regardless of the other levels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SumCapacity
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

open FiniteLadder
attribute [-instance] Fintype.decidablePiFintype
variable {u : Fin d → Z} {D L : ℕ}


abbrev Can (F : Z → ℝ) (ρ : Mat Z) (n : ℕ) :=
  PhaseDrift.Possible (BandDetune.Unknown F) F ρ n

structure Alphabet (F : Z → ℝ) (ρ : Mat Z) (u : Fin d → Z) : Prop where
  live : ∀ i, ∃ y, ρ (u i) y ≠ 0
  inj : Function.Injective (F ∘ u)

def word (u : Fin d → Z) (w : I → Fin d) := u ∘ w

omit [Fintype Z] [Fintype I] in
theorem unique (a : Alphabet F ρ u) {v w : I → Fin d}
    (b : ∀ k, F (word u v k) = F (word u w k)) : v = w :=
  funext fun k => a.inj (b k)

theorem group (h : State ρ) (a : Alphabet F ρ u)
    (m : ¬Can F ρ (Fintype.card I)) (S : Finset (I → Fin d))
    (b : SliceRead.Flat (PhaseDrift.frequency (F ∘ u)) S) :
    S.card ≤ ρ.rank ^ Fintype.card I := by
  let T := S.image (word u)
  have p : SliceRead.Flat (PhaseDrift.frequency F) T := by
    intro x v y w
    obtain ⟨i,i₀,rfl⟩ := mem_image.mp v
    obtain ⟨j,j₀,rfl⟩ := mem_image.mp w
    exact b i i₀ j j₀
  have c : Covers (plain ρ I) T := by
    by_contra g
    apply m
    apply (TimeRead.exact h I).mpr
    apply TimeRead.active p _ _ g
    · intro x e
      obtain ⟨i,_,rfl⟩ := mem_image.mp e
      exact fun k => a.live (i k)
    intro x v y w l
    obtain ⟨i,_,rfl⟩ := mem_image.mp v
    obtain ⟨j,_,rfl⟩ := mem_image.mp w
    exact congrArg (word u) (unique a l)
  have e : T.card = S.card := card_image_of_injective S
    (fun _ _ g => unique a fun k => congrArg F (congrFun g k))
  have y : (rows (plain ρ I) T).rank ≤ (plain ρ I).rank :=
    Matrix.rank_submatrix_le (fun j : T => j.val) (Equiv.refl _) _
  rw [CircuitRead.full.mp c,e] at y
  exact y.trans (power ρ I)

end ClockNetwork.SumCapacity
