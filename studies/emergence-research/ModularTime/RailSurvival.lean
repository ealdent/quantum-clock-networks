import ModularTime.RailMoments

noncomputable section
namespace ModularTime.Transport
open Filter Topology

open Finset
open scoped ComplexConjugate

def intensity (c : ℕ → ℂ) (n : ℕ) :=
   ∑ j ∈ range (n+1), c j * conj (c (n-j))

variable {a b : ℕ → ℂ} {m n : ℕ}

theorem intensity_eq (same : ∀ i, i ≤ n → a i=b i) : intensity a n=intensity b n := by
  unfold intensity
  refine sum_congr rfl ?_
  intro i hi
  rw [same i (Nat.le_of_lt_succ (mem_range.mp hi)),same (n-i) (Nat.sub_le _ _)]

theorem single (hm : m ≤ n)
    (same : ∀ i, i ≤ n → i ≠ m → a i=b i) :
    intensity a n-intensity b n =
     (a m-b m)*conj (a (n-m))+b (n-m)*conj (a m-b m) := by
  have u : ∑ j ∈ range (n+1), (a j-b j)*conj (a (n-j)) =
      (a m-b m)*conj (a (n-m)) := by
    apply sum_eq_single_of_mem m (mem_range.mpr (by omega))
    intro i h ne
    rw [same i (Nat.le_of_lt_succ (mem_range.mp h)) ne,sub_self,zero_mul]
  have v : ∑ j ∈ range (n+1), b j*conj (a (n-j)-b (n-j)) =
      b (n-m)*conj (a m-b m) := by
    rw [sum_eq_single_of_mem (n-m) (mem_range.mpr (by omega)),Nat.sub_sub_self hm]
    intro i h ne
    rw [mem_range] at h
    rw [same (n-i) (Nat.sub_le _ _) (by omega),sub_self,map_zero,mul_zero]
  rw [← u,← v,← sum_add_distrib,intensity,intensity,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i _
  rw [map_sub]
  ring

def amplitude (a : ℕ → ℂ) (n : ℕ) := (-Complex.I)^n*a n/n.factorial

theorem changed_odd {d : ℕ} {r : ℝ} (h : a (2*d+1)-b (2*d+1)=r) :
    amplitude a (2*d+1)-amplitude b (2*d+1) =
     (-1:ℂ)^d*(-Complex.I)*(r:ℂ)/((2*d+1).factorial:ℂ) := by
  rw [amplitude,amplitude,← sub_div,← mul_sub,h,pow_succ,pow_mul,neg_sq,Complex.I_sq]

theorem series_change {d : ℕ} {r s : ℝ} (e : 0<d)
    (same : ∀ j, j ≤ 2*d → a j=b j)
    (zero : a 0=1) (one : a 1=s)
    (odd : a (2*d+1)-b (2*d+1)=r)
    (even : a (2*d+2)=b (2*d+2)) :
    intensity (amplitude a) (2*d+1)=intensity (amplitude b) (2*d+1) ∧
    intensity (amplitude a) (2*d+2)-intensity (amplitude b) (2*d+2) =
     (2:ℂ)*(-1:ℂ)^d*s*r/((2*d+1).factorial:ℂ) := by
  have t : ∀ j, j ≤ 2*d+2 → j ≠ 2*d+1 → amplitude a j=amplitude b j := by
    intro j u v
    have h : a j=b j := by
      by_cases w : j ≤ 2*d
      · exact same j w
      · rw [show j=2*d+2 by omega,even]
    rw [amplitude,amplitude,h]
  constructor
  · apply sub_eq_zero.mp
    rw [single (le_refl (2*d+1)) (fun j h => t j (by omega)),Nat.sub_self,changed_odd odd,
      ← t 0 (by omega) (by omega),amplitude,zero]
    simp
    ring
  · rw [single (show 2*d+1 ≤ 2*d+2 by omega) t,changed_odd odd,
      show 2*d+2-(2*d+1)=1 by omega,← t 1 (by omega) (by omega),amplitude,one]
    simp
    ring_nf
    rw [Complex.I_sq]
    ring

end ModularTime.Transport

