import ScaleTTPairMatch

/-! # Exact quadratic vacuum and one-particle matrix blocks -/
noncomputable section
namespace ADM.Quantum.ScaleTT
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeChart Bargmann
open LatticeTT (freqSq freq)
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2650
set_option maxHeartbeats 970000

variable {S : Finset Site} {s c r : ℝ} (b : Frame) (u : LatticeChart.Chart S s c)

theorem matrix_pair_eq (h : Inside s u.t ((r,0,0) : Input S)) (i : ↥S) :
    matrix b u r {(i,true),(i,false)} 0 = (b.pairAmplitude r i.val : ℂ) :=
  matrix_pair b u h i

theorem matrix_pair_zero_iff (h : Inside s u.t ((r,0,0) : Input S)) (i : ↥S) :
    matrix b u r {(i,true),(i,false)} 0 = 0 ↔
    b.width i.val ^ 2 = Real.exp r ^ 2 * freq i.val.1.val / 2 := by
  rw [matrix_pair_eq b u h,Complex.ofReal_eq_zero,b.pair_zero_iff]

theorem matrix_pair_epoch (h : Inside s u.t ((r,0,0) : Input S)) (i : ↥S) :
    matrix b u r {(i,true),(i,false)} 0 = 0 ↔ r = b.epoch i.val := by
  rw [matrix_pair_eq b u h,Complex.ofReal_eq_zero,b.pair_zero_iff_epoch]

theorem matrix_pair_unique {t : ℝ} (h : Inside s u.t ((r,0,0) : Input S))
    (ht : Inside s u.t ((t,0,0) : Input S)) (i : ↥S)
    (hr : matrix b u r {(i,true),(i,false)} 0 = 0)
    (hz : matrix b u t {(i,true),(i,false)} 0 = 0) : r = t :=
  ((matrix_pair_epoch b u h i).mp hr).trans ((matrix_pair_epoch b u ht i).mp hz).symm

theorem matrix_two_zero (h : Inside s u.t ((r,0,0) : Input S))
    (hw : ∀ i : ↥S, b.width i.val ^ 2 = Real.exp r ^ 2 * freq i.val.1.val / 2)
    (i j : Mode S) : matrix b u r {i,j} 0 = 0 := by
  rw [matrix_two_vacuum b u h,oppositeAmplitude,
    (b.pair_zero_iff r i.1.val).mpr (hw i.1),ite_self,Complex.ofReal_zero]

theorem matrix_two_zero_iff (h : Inside s u.t ((r,0,0) : Input S)) :
    (∀ μ : Occ S, μ.card = 2 → matrix b u r μ 0 = 0) ↔
    ∀ i : ↥S, b.width i.val ^ 2 = Real.exp r ^ 2 * freq i.val.1.val / 2 := by
  constructor
  · exact fun hz i => (matrix_pair_zero_iff b u h i).mp (hz _ (Multiset.card_pair _ _))
  · intro hw μ hm
    obtain ⟨i,j,rfl⟩ := Multiset.card_eq_two.mp hm
    exact matrix_two_zero b u h hw i j

theorem matrix_low_zero (h : Inside s u.t ((r,0,0) : Input S))
    (hw : ∀ i : ↥S, b.width i.val ^ 2 = Real.exp r ^ 2 * freq i.val.1.val / 2)
    (μ : Occ S) (hm : μ.card ≤ 2) : matrix b u r μ 0 = 0 := by
  rcases (show μ.card = 0 ∨ μ.card = 1 ∨ μ.card = 2 by omega) with h₀ | h₁ | h₂
  · rw [Multiset.card_eq_zero.mp h₀]
    exact matrix_zero b u h
  · obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp h₁
    exact matrix_one_vacuum b u h i
  · exact (matrix_two_zero_iff b u h).mpr hw μ h₂

theorem matrix_one_diagonal (h : Inside s u.t ((r,0,0) : Input S))
    (hw : ∀ i : ↥S, b.width i.val ^ 2 = Real.exp r ^ 2 * freq i.val.1.val / 2)
    (i j : Mode S) : matrix b u r {i} {j} =
      if i = j then Complex.ofReal (b.hbar * freq i.1.val.1.val / Real.exp r) else 0 := by
  rw [matrix_one_one b u h,sameAmplitude,b.oneEnergy_match i.1.val (hw i.1)]
  split <;> simp

theorem matrix_one_lower (h : Inside s u.t ((r,0,0) : Input S)) (i : Mode S) :
    b.hbar * freq i.1.val.1.val / Real.exp r ≤ (matrix b u r {i} {i}).re := by
  rw [matrix_one_one b u h,sameAmplitude,if_pos rfl,Complex.ofReal_re]
  exact b.oneEnergy_min r i.1.val

theorem matrix_one_min_iff (h : Inside s u.t ((r,0,0) : Input S)) (i : ↥S) (d : Bool) :
    (matrix b u r {(i,d)} {(i,d)}).re = b.hbar * freq i.val.1.val / Real.exp r ↔
    matrix b u r {(i,true),(i,false)} 0 = 0 := by
  rw [matrix_one_one b u h,sameAmplitude,if_pos rfl,Complex.ofReal_re,matrix_pair_zero_iff b u h]
  exact b.oneEnergy_min_iff r i.val

#print axioms matrix_pair_unique
#print axioms matrix_two_zero_iff
#print axioms matrix_low_zero
#print axioms matrix_one_diagonal
#print axioms matrix_one_min_iff
end ADM.Quantum.ScaleTT
