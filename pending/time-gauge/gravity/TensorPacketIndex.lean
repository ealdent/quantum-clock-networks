import TensorPacketOperators

/-! # Reindexing the quadratic ADM source by the packet parameter

Before deleting the first correction its coefficients occupy slots
0, 2, 4, ... . Deleting slot zero and shifting by two gives the tail. -/
noncomputable section
namespace ADM.Quantum.Response.Order.TensorSeries
open TorusSpace Wheeler HJ Retarded
open Finset
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000


variable (c : ℝ) (N : R)

def slot (n : ℕ) : Integrated :=
  if n % 2 = 0 then correction c (n / 2) else 0

theorem slot_zero : slot c 0 = correction c 0 := rfl

theorem slot_one : slot c 1 = 0 := by simp [slot]

theorem slot_tail (n : ℕ) : slot c (n+2) = tail c n := by
  rw [slot,tail,show (n+2) % 2 = n % 2 by omega,show (n+2) / 2 = n / 2 + 1 by omega]

theorem slot_even (n : ℕ) : slot c (2*n) = correction c n := by simp [slot]

def slotQuad (n : ℕ) : Integrated :=
  ∑ i ∈ antidiagonal n, pairAt N (slot c i.1) (slot c i.2)

private theorem vanish (p : ℕ × ℕ) (h : ¬ (p.1 % 2 = 0 ∧ p.2 % 2 = 0)) :
    pairAt N (slot c p.1) (slot c p.2) = 0 := by
  have nil (j : ℕ) (hj : j % 2 ≠ 0) : slot c j = 0 := by rw [slot,if_neg hj]
  by_cases hp : p.1 % 2 = 0
  · rw [nil p.2 (fun e => h ⟨hp,e⟩),map_zero]
  · rw [nil p.1 hp,map_zero,LinearMap.zero_apply]

theorem slotQuad_even (n : ℕ) : slotQuad c N (2*n) =
    ∑ i ∈ antidiagonal n, pairAt N (correction c i.1) (correction c i.2) := by
  let twice : ℕ × ℕ → ℕ × ℕ := fun i => (2*i.1,2*i.2)
  have inj : Function.Injective twice := by
    intro i j h
    simp only [twice,Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have sub : (antidiagonal n).image twice ⊆ antidiagonal (2*n) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [mem_antidiagonal] at hj ⊢
    change 2*j.1 + 2*j.2 = 2*n
    rw [← mul_add,hj]
  have supp : ∀ i ∈ antidiagonal (2*n), i ∉ (antidiagonal n).image twice →
      pairAt N (slot c i.1) (slot c i.2) = 0 := by
    intro i hi h
    apply vanish
    intro e
    rw [mem_antidiagonal] at hi
    apply h
    refine mem_image.mpr ⟨(i.1 / 2,i.2 / 2),mem_antidiagonal.mpr ?_,?_⟩
    · change i.1 / 2 + i.2 / 2 = n
      omega
    · change (2 * (i.1 / 2),2 * (i.2 / 2)) = i
      exact Prod.ext (show 2 * (i.1 / 2) = i.1 by omega)
        (show 2 * (i.2 / 2) = i.2 by omega)
  rw [slotQuad,← Finset.sum_subset sub supp,Finset.sum_image inj.injOn]
  simp only [twice,slot_even]

theorem slotQuad_odd (n : ℕ) : slotQuad c N (2*n+1) = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  rw [mem_antidiagonal] at hp
  apply vanish
  omega

theorem slot_equation (hc : c ≠ 0) (n : ℕ) :
    linearSource c N n + slotQuad c N n = 0 := by
  rcases Nat.even_or_odd n with ⟨k,e⟩|⟨k,e⟩
  · rw [e,←two_mul,linearSource,tail_even,slotQuad_even]
    exact system.higher c hc N k
  · rw [e,linearSource,tail_odd,map_zero,smul_zero,slotQuad_odd,add_zero]

#print axioms slotQuad_even
#print axioms slotQuad_odd
#print axioms slot_equation
end ADM.Quantum.Response.Order.TensorSeries
