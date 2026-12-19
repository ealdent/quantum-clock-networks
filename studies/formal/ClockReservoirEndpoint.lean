import Formal.ClockReservoirScatter

/-!
Each input level has two embeddings in the extended
ladder. The shifted copy starts at one. The original
copy ends before the last level and contributes zero there.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable (n : ℕ) [NeZero n]

def stay (n : ℕ) : Fin n ↪ Fin (n+1) :=
  ⟨Fin.castSucc,Fin.castSucc_injective _⟩
def rise (n : ℕ) : Fin n ↪ Fin (n+1) :=
  ⟨Fin.succ,Fin.succ_injective _⟩

omit [NeZero n] in
theorem extended (j : Fin (n+1)) :
    scatter (stay n) (wave n) j = (unit n j.val:ℂ) := by
  by_cases a : j.val < n
  · let i : Fin n := ⟨j.val,a⟩
    have w : j = stay n i := Fin.ext rfl
    rw [w,inserted]
    rfl
  have b : j.val = n := by omega
  have z : unit n j.val = 0 := by simp [b,unit,height,step]
  rw [z,Complex.ofReal_zero]
  simp only [scatter,LinearMap.coe_mk,AddHom.coe_mk]
  refine sum_eq_zero fun i _ => if_neg fun h => ?_
  have e := congrArg Fin.val h
  exact a (e ▸ (show (stay n i).val < n from i.isLt))

theorem one_step :
    dot (scatter (rise n) (wave n)) (scatter (stay n) (wave n)) = (matchRate n:ℂ) := by
  rw [pushed,dot,← neighbors,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [extended,wave,Complex.conj_ofReal,Complex.ofReal_mul]
  simp [rise]

theorem opposite :
    dot (scatter (stay n) (wave n)) (scatter (rise n) (wave n)) = (matchRate n:ℂ) := by
  rw [← dual,one_step,Complex.conj_ofReal]

theorem same (e : Fin n ↪ Fin (n+1)) :
    dot (scatter e (wave n)) (scatter e (wave n)) = 1 := by
  rw [dot_self,scatter_iso,normalized,Complex.ofReal_one]

end ClockNetwork.Reservoir
