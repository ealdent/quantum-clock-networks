import Formal.ClockPhaseCodeFourier

/-!
Place each nonzero Fourier row in its own earlier window. The
zero row is the actual target. All the required window lengths
are finite, with no assumed bound on the waiting cost.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCode
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
variable {a ε z : ℝ} {r : Fin 28 → ℝ}

def Near (a ε : ℝ) (r : Fin 28 → ℝ) :=
  ∀ k i, ‖rotation (a*levels i) (r k) - rotation (tone i) (tick k)‖ < ε

theorem visits (h : a ≠ 0) (p : 0 < ε) (v : z ≤ 0) :
    ∃ r : Fin 28 → ℝ, r 0 = 0 ∧ Function.Injective r ∧
      (∀ k, k ≠ 0 → r k < z) ∧ Near a ε r := by
  choose L d w using fun k => approach (scaled h) (tick k) p
  let M := ∑ k, L k
  have bound (i : Fin 28) : L i ≤ M := single_le_sum (fun k _ => d k) (mem_univ i)
  have b : 0 ≤ M := (d 0).trans (bound 0)
  let start (k : Fin 28) := z - (k.val:ℝ)*(M+1)
  choose u e m using fun k => w k (start k)
  have earlier (i j : Fin 28) (l : i < j) : u j < start i := by
    have q : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from l)
    apply (e j).2.trans_lt
    unfold start
    nlinarith [mul_le_mul_of_nonneg_right q (show 0 ≤ M+1 by linarith),bound j]
  have first (j : Fin 28) (l : j ≠ 0) : u j < z := by
    simpa [start] using earlier 0 j (Fin.pos_of_ne_zero l)
  have sep : Function.Injective u := by
    intro i j q
    rcases lt_trichotomy i j with l|l|l
    · exact (((earlier i j l).trans_le (e i).1).ne q.symm).elim
    · exact l
    exact (((earlier j i l).trans_le (e j).1).ne q).elim
  refine ⟨fun i => if i = 0 then 0 else u i,if_pos rfl,?_,?_,?_⟩
  · intro i j q
    dsimp only at q
    split_ifs at q with l g
    · exact l.trans g.symm
    · exact ((first j g).trans_le v).ne' q |>.elim
    · exact ((first i l).trans_le v).ne q |>.elim
    exact sep q
  · intro i l
    simp only [if_neg l]
    exact first i l
  intro i j
  by_cases l : i = 0
  · simpa [l,rotation,tick] using p
  simp only [if_neg l]
  exact m i j

end ClockNetwork.PhaseCode
