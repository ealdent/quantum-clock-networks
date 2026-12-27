import Formal.ClockCompactGridCounts

/-!
Use one affine constraint for each ordered pair of words of the target length. Endpoints stay fixed and only interior labels can move.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CompactGrid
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

variable {L D : ℕ} {o z : Fin d} {w : Fin d → ℕ}

variable {X Y : I → Fin d}


def level (D : ℕ) (o z : Fin d) (w : Fin d → ℕ) (i : Fin d) : ℝ :=
  i.val + if inner o z i then (w i:ℝ)/D else 0

def slope (D : ℕ) (o z : Fin d) (X Y : I → Fin d) (i : Fin d) :=
  if inner o z i then diff X Y i/D else 0

theorem expansion (D : ℕ) (o z : Fin d) (w : Fin d → ℕ) (X Y : I → Fin d) :
    PhaseDrift.frequency (level D o z w) X - PhaseDrift.frequency (level D o z w) Y =
      (∑ i, diff X Y i*i.val) + ∑ i, slope D o z X Y i * w i := by
  rw [subtract,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases b : inner o z i
  · simp only [level,slope,if_pos b];ring
  simp [level,slope,b]

theorem pack (p : 0 < D) (a : o.val = 0) (b : 0 < z.val) (r : ℕ) :
    ∃ w : Fin d → ℕ, (∀ i, w i ≤ d^(2*r)) ∧
      ∀ X Y : Fin r → Fin d, PhaseDrift.frequency (level D o z w) X =
        PhaseDrift.frequency (level D o z w) Y → PhaseDrift.counts X = PhaseDrift.counts Y := by
  let Pair := (Fin r → Fin d) × (Fin r → Fin d)
  obtain ⟨w,h,g⟩ := avoid (fun q : Pair => slope D o z q.1 q.2)
    (fun q => ∑ i, diff q.1 q.2 i * i.val) univ
  refine ⟨w,fun i => ?_,fun X Y e => ?_⟩
  · simpa [Pair,two_mul,pow_add] using h i
  have y : level D o z w o = 0 := by simp [level,inner,a]
  have t : level D o z w z ≠ 0 := by simp [level,inner,b.ne']
  refine endpoints y t e (fun i u => ?_)
  by_contra v
  have k : slope D o z X Y i ≠ 0 := by
    rw [slope,if_pos u]
    exact div_ne_zero v (by positivity)
  exact g (X,Y) ⟨i,mem_univ _,k⟩ ((expansion D o z w X Y).symm.trans (sub_eq_zero.mpr e))

end ClockNetwork.CompactGrid
