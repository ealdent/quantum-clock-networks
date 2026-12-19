import Formal.RingCube

/-!
The two parity identities persist under calibration. At zero defect all
ordinary entries agree. A nonzero common value would force both corner
entries to equal it, in conflict with their coherent normalization.
-/
noncomputable section
namespace RingParity
open RingMissing RingStation RingGraph RingObservation RingTensor RingProduct
open RingCube RingForest RingRows

variable {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {R : RingHaar.Ring E} {X : Links E L} {g : E → Three} {p : Three → E}
    {b : Finset E → ℂ}

def align (b : Finset E → ℂ) (U : Report E) (d : E) (s : Finset E) := gauge U d s * b s

theorem center_align (b : Finset E → ℂ) (U : Report E) (d : E) :
    central (align b U d) = central b := by
  simp only [central,align,gauge_full,one_mul]
  simp [RingForest.gauge]

theorem response_align (b : Finset E → ℂ) (U : Report E) (d : E) (s : Finset E) :
    response (align b U d) s = adjusted b U d s := by
  unfold response adjusted
  rw [center_align,response]
  split
  · rename_i h
    rcases h with rfl|rfl
    · simp [RingForest.gauge]
    · rw [gauge_full,one_mul]
  · rfl

def phaseRow (v : Rows E (Input L)) (U : Report E) (d : E) : Rows E (Input L) :=
  fun i k => (if k.1.1 = 1 then correction U d i else 1) * v i k

theorem align_signal (R : RingHaar.Ring E) (X : Links E L)
    (v : Rows E (Input L)) (U : Report E) (d : E) :
    align (signal (basis R X) v) U d = signal (basis R X) (phaseRow v U d) := by
  funext s
  simp only [align,signal,reduceBra,phaseRow,Finset.prod_mul_distrib]
  have phase (f : Aux L) : (∏ i, if (basis R X (s,f) i).1.1 = 1 then correction U d i else 1)
      = gauge U d s := by
    change (∏ i, if RingStation.value s i = 1 then correction U d i else 1) = _
    simp only [value_one,Finset.prod_ite_mem,Finset.univ_inter,RingForest.gauge]
  simp only [phase,← Finset.mul_sum]
  ring

theorem aligned (w : Blind R X p g) (v : Rows E (Input L)) (U : Report E) (d : E) :
    Parity p (align (signal (basis R X) v) U d) := by
  rw [align_signal]
  exact cube w _

theorem corner (many : 4 ≤ Fintype.card E) (h : Parity p b) (nz : central b ≠ 0)
    (eq : ∀ s, response b s = central b) (c : Bool) :
    b (side c ∅) = central b := by
  have common (s : Finset E) (ne : s.Nonempty) (size : s.card ≤ 3) :
      b (side c s) = central b := by
    have e := ne.ne_empty
    have u := (Finset.card_lt_iff_ne_univ s).mp (by omega)
    have d := eq (side c s)
    cases c
    · simpa [response,side,e,u] using d
    · simpa [response,side,e,u] using d
  have a (i : E) := common {i} (by simp) (by simp)
  have d (i j : E) := common {i,j} (by simp) (Finset.card_le_two.trans (by decide))
  have f (i j k : E) := common {i,j,k} (by simp) Finset.card_le_three
  have z := h c
  rw [Fin.prod_univ_four,Fin.prod_univ_four] at z
  change b (side c ∅) * b (side c {p 0,p 1}) * b (side c {p 0,p 2}) * b (side c {p 1,p 2}) =
    b (side c {p 0}) * b (side c {p 1}) * b (side c {p 2}) * b (side c {p 0,p 1,p 2}) at z
  rw [d,d,d,a,a,a,f] at z
  exact mul_right_cancel₀ nz (mul_right_cancel₀ nz (mul_right_cancel₀ nz z))

theorem vanishing (many : 4 ≤ Fintype.card E) (h : Parity p b)
    (eq : ∀ s, response b s = central b) : central b = 0 := by
  by_contra nz
  have a : b ∅ = central b := corner many h nz eq false
  have d : b Finset.univ = central b := by simpa [side] using corner many h nz eq true
  have q : rootTwo * central b = b ∅ + b Finset.univ := by
    rw [central,mul_div_cancel₀ _ rootTwo_ne]
  rw [a,d] at q
  exact not_two (mul_right_cancel₀ nz (by rw [q,add_mul,one_mul]))

end RingParity
