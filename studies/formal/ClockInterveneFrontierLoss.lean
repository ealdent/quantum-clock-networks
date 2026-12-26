import Formal.ClockInterveneFrontierLadder

/-! The deficit from perfect detection is the sum over the integer energy bands of a rectangular ladder. A prefix and its reflection are the only bands that can contribute at the reciprocal thresholds. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
def multiplicity (a b s : ℕ) := min (s+1) a - (s+1-b)

def missed (α : ℝ) (m : ℕ) : ℝ := m * (1 - min 1 (m * α))

theorem miss_nonneg (α : ℝ) (m : ℕ) : 0 ≤ missed α m :=
  mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr (min_le_left _ _))

theorem spec (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    spectrum (ladder a b) = (range (a+b-1)).image (Nat.cast : ℕ → ℝ) := by
  ext s
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨x.1.val+x.2.val,mem_range.mpr (by omega),by simp [ladder,sumLaw,step]⟩
  intro h
  obtain ⟨s,g,rfl⟩ := mem_image.mp h
  rw [mem_range] at g
  have p : (band (ladder a b) s).Nonempty := card_pos.mp (by rw [numbered]; omega)
  obtain ⟨x,t⟩ := p
  exact mem_image.mpr ⟨x,mem_univ _,(mem _ _ _).mp t⟩

variable {a b : ℕ}
theorem deficit (ha : 0 < a) (hb : 0 < b) (α : ℝ) :
    (a:ℝ)*b*(1 - curve (ladder a b) α) =
    ∑ s ∈ range (a+b-1), missed α (multiplicity a b s) := by
  haveI : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
  haveI : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  let G := ladder a b
  have y : (Fintype.card (Cell a b):ℝ) = (a:ℝ)*b := by simp [Cell]
  have z : (a:ℝ)*b * curve G α =
      ∑ s ∈ spectrum G, count G s * credit G α s := by
    rw [← y,curve,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  rw [mul_sub,mul_one,z,← y,← total_count G,← sum_sub_distrib]
  unfold G
  rw [spec _ _ ha hb,sum_image (Nat.cast_injective (R:=ℝ)).injOn]
  refine sum_congr rfl fun s _ => ?_
  rw [credit,count,numbered]
  simp only [missed,multiplicity,mul_sub,mul_one]

def lost (α : ℝ) (n : ℕ) := ∑ i ∈ range n, missed α (i+1)

theorem split_loss {n : ℕ} (p : n < a) (q : n < b) (α : ℝ) :
    (a:ℝ)*b*(1 - curve (ladder a b) α) =
    2*lost α n + ∑ i ∈ range (a+b-1-2*n), missed α (multiplicity a b (n+i)) := by
  rw [deficit (by omega) (by omega)]
  let c := a+b-1-2*n
  rw [show a+b-1 = n+c+n by unfold c; omega,sum_range_add,sum_range_add]
  have start : ∑ i ∈ range n, missed α (multiplicity a b i) = lost α n := by
    refine sum_congr rfl fun i h => ?_
    rw [mem_range] at h
    rw [show multiplicity a b i = i+1 by unfold multiplicity; omega]
  have finish : ∑ i ∈ range n, missed α (multiplicity a b (n+c+i)) = lost α n := by
    rw [lost,← sum_range_reflect (fun i => missed α (i+1)) n]
    refine sum_congr rfl fun i h => ?_
    rw [mem_range] at h
    rw [show multiplicity a b (n+c+i) = n-1-i+1 by unfold multiplicity c; omega]
  rw [start,finish,show n+c+n-2*n = c by unfold c; omega]
  ring
end Frontier

end ClockNetwork.Intervene.Visibility
