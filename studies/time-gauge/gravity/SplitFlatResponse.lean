import SplitFlatDouble
import SplitFlatVac
import SplitFlatPair

/-! # Spatially separated two-particle production at flat positive data -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

theorem wick_linear {ι : Type} (F : Family ι Repeat.End) (c : ℝ) (v : ι → ℝ) (P : Block ι) :
    (traced (fun a => c * v a) P).wick F = (c:ℂ) • (traced v P).wick F := by
  rw [←Block.wick_scale]
  apply wick_ext
  intro x
  simp only [traced,Block.eval_collect,Block.eval_scale,eval_per,slots_index,Block.eval_atom,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem vary_displaced (x : Cell n) (z : Raw n) (d : ℝ) (P : Chart n Slot) :
    Repeat.act (minusP x) (P.wick (Semi.displaced (Fock n) z d)) =
      ((d * count n:ℝ):ℂ) • (traced (pulse x) P).wick (Semi.displaced (Fock n) z d) := by
  have h : Varies (Semi.displaced (Fock n) z d) (minusP x) (fun a => (d * count n) * pulse x a) := by
    intro a
    rw [Semi.displaced_φ,map_add,map_smul,act_right,smul_zero,zero_add,
      map_smul,minusP_varies x a,smul_smul]
    simp only [mul_assoc,Complex.ofReal_mul]
  rw [h.wick,wick_linear]

theorem packet_read (x : Cell n) (X : Repeat.End) :
    Grid.gram (packet x) (X 1) = vacuum (test x * (test (jump x) * X)) := by
  rw [←mul_assoc,swap_of_zero (test_self (jump x) x),vact,packet]
  simp only [Module.End.mul_apply,gram_test]

theorem different (hn : 20 ≤ n) (x : Cell n) : x ≠ jump x := by
  intro h
  have r := Cost.Within.refl 2 x
  exact jump_separated hn x (h ▸ r : Cost.Within 2 x (jump x))

def displacedNormal (n : ℕ) (d : ℝ) : Repeat.End :=
  (grid n (normal 1)).wick (Semi.displaced (Fock n) (diagStep n) d)

theorem response_packet (hn : 20 ≤ n) (d : ℝ) (x : Cell n) :
    Grid.gram (packet x) (displacedNormal n d 1) =
      ((3 * d^2 * count n / (32 * mesh n ^ 2):ℝ):ℂ) := by
  rw [packet_read,displacedNormal]
  have h := double_ward 1 (diagStep n) d x (jump x) (different hn x)
  dsimp only at h
  rw [vary_displaced,map_smul,vary_displaced,map_smul,map_smul,smul_eq_mul,
    smul_eq_mul,vac_displaced,mixed_eval hn] at h
  apply mul_left_cancel₀ (show (4:ℂ) ≠ 0 by norm_num)
  rw [←h]
  have hc : (count n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (count_pos n).ne'
  have hm : (mesh n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mesh_pos n).ne'
  push_cast
  field_simp
  ring

#print axioms wick_linear
#print axioms vary_displaced
#print axioms packet_read
#print axioms different
#print axioms response_packet

end ADM.Split.FlatPair
