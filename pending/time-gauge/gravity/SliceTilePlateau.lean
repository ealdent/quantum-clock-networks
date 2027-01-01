import SliceTileSum

/-! # A common time domain and finite index sets at each scale -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Mesh
variable {r t : ℝ} {i j : ℤ} {n : ℕ}

/-- Outside the unit time interval freeze both the target and the readout.
This allows ordinary global operator-norm continuity statements. -/
def stamp (t : ℝ) := max (-1/2) (min (1/2) t)

theorem stamp_small (t : ℝ) : |stamp t| ≤ 1/2 :=
  abs_le.mpr ⟨by rw [stamp,neg_div]; exact le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem stamp_le (t : ℝ) : |stamp t| ≤ 1 :=
  (stamp_small _).trans (by norm_num)

theorem stamp_eq (ht : |t| ≤ 1/2) : stamp t = t := by
  obtain ⟨ha,hb⟩ := abs_le.mp ht
  rw [stamp,min_eq_right hb,max_eq_right (by linarith)]

theorem stamp_cont : Continuous stamp := by unfold stamp; fun_prop

theorem stamp_unit (r t : ℝ) : |stamp r - stamp t| ≤ 1 := by
  obtain ⟨ha,hb⟩ := abs_le.mp (stamp_small r)
  obtain ⟨hc,hd⟩ := abs_le.mp (stamp_small t)
  rw [abs_le]
  constructor <;> linarith

theorem stamp_short (r t : ℝ) : |stamp r - stamp t| ≤ |r-t| := by
  unfold stamp
  simp only [max_def,min_def]
  have hh := abs_nonneg (r-t)
  have hs := neg_le_abs (r-t)
  have hu := le_abs_self (r-t)
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

def cover (n : ℕ) : Finset (ℤ × ℤ) :=
  let F := Finset.Icc (⌊pos (n+1) (-1)⌋-6) (⌊pos (n+1) 1⌋+7)
  F ×ˢ F

theorem strip_le (n : ℕ) (t : ℝ) : strip n (stamp t) ⊆ cover n := by
  have hm : Monotone (fun x => ⌊pos (n+1) x⌋) :=
    fun _ _ h => Int.floor_mono (div_le_div_of_nonneg_right h (size_pos (n+1)).le)
  obtain ⟨ha,hb⟩ := abs_le.mp (stamp_le t)
  have hl : ⌊pos (n+1) (-1)⌋ ≤ ⌊pos (n+1) (stamp t)⌋ := hm ha
  have hu : ⌊pos (n+1) (stamp t)⌋ ≤ ⌊pos (n+1) 1⌋ := hm hb
  intro p hp
  simp only [cover,strip,Finset.mem_product,cells,Finset.mem_Icc] at hp ⊢
  omega
#print axioms stamp_small
#print axioms stamp_le
#print axioms stamp_eq
#print axioms stamp_cont
#print axioms stamp_unit
#print axioms stamp_short
#print axioms strip_le

end Mesh

end ADM.Slice
