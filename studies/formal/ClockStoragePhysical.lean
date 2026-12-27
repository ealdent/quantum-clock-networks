import Formal.ClockStorageList

/-!
A finite independent reference cannot give an exact reading of
the completion bit. The sharp asymptotic statement reduces to a
single arithmetic independence test on the displayed 18 numbers.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Storage
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (φ ψ : Source d) {G : Operator X} {δ : ℝ} (P : Pair G δ) (a : ℝ)
variable (s : SymmetricOp G) (f : weight φ = 1) (l : weight ψ = 1)
variable (hd : 2 ≤ d) (j : a ≠ 0)
include s f l hd

theorem links :
    ∃ L : Fin 18 → Link (Apparatus.system φ ψ P a) (lamp d (Bank d X)),
      ∀ i, (L i).gap = a * gaps i :=
  Classical.axiomOfChoice (fun i => physical φ ψ f l hd P a s (seen i))

include j
theorem no_perfect : sizesOf φ ψ P a 0 = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro n ⟨W,inst,r,_,q⟩
  obtain ⟨L,h⟩ := links φ ψ P a s f l hd
  exact exact_obstruction (system_herm φ ψ P a s) sharp (L 0)
    (by rw [h];exact mul_ne_zero j first_positive.ne') q

theorem if_independent (t : Independent gaps) :
    order (Apparatus.system φ ψ P a) (lamp d (Bank d X)) 9 := by
  obtain ⟨L,h⟩ := links φ ψ P a s f l hd
  apply certificate φ ψ P a s f l L
  intro y k
  apply t y
  apply (mul_eq_zero.mp (show a*(∑ i, (y i:ℝ)*gaps i) = 0 from ?_)).resolve_left j
  rw [mul_sum,← k]
  exact sum_congr rfl fun i _ => by dsimp only; rw [h];ring

end ClockNetwork.Storage
