import SliceWeylReserveCode

/-! # Exact massless reserve energies on decoded lattice labels -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Reserve
open Filter WaveSharp
open Scalar (omega)
open scoped Real Topology
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000

theorem omega_forward (L : ℕ) (i : Fin 3) : omega (forward L i) = L := by
  unfold omega
  rw [Finset.sum_eq_single (i+1)]
  · simp [forward,Real.sqrt_sq]
  · intro j _ hj
    simp [forward,Pi.single_eq_of_ne hj]
  · simp

private theorem backward_component (L : ℕ) (i : Fin 3) (n : ℤ) (j : Fin 3) :
    (backward L i n j:ℝ)^2 = (if j = i+1 then (L:ℝ)^2 else 0)
      + (if j = i then (n:ℝ)^2 else 0) := by
  by_cases he : j = i+1
  · subst j
    simp [backward,forward]
  · by_cases hj : j = i
    · subst j; simp [backward,forward,he]
    · simp [backward,forward,he,hj]

theorem omega_backward (L : ℕ) (i : Fin 3) (n : ℤ) :
    omega (backward L i n) = Real.sqrt ((L:ℝ)^2 + (n:ℝ)^2) := by
  simp [omega,backward_component,Finset.sum_add_distrib]

theorem pair_total (L : ℕ) (i : Fin 3) (n : ℤ) :
    total (pair L i n) = L + Real.sqrt ((L:ℝ)^2 + (n:ℝ)^2) := by
  simp only [total,pair,Multiset.map_add,Multiset.map_singleton,Multiset.sum_add,
    Multiset.sum_singleton,code.symm_apply_apply,omega_forward,omega_backward]

theorem reserve_total (L : ℕ) (P : Momentum) :
    total (reserve L P) = 6*(L:ℝ) + bill L P := by
  let c : Occ →+ ℝ :=
    ⟨⟨total,by simp [total]⟩,by intro x y; simp [total,Multiset.map_add]⟩
  change c (∑ i, pair L i (P i)) = _
  rw [map_sum]
  change ∑ i, total (pair L i (P i)) = _
  simp only [pair_total,bill,Fin.sum_univ_three]
  ring

theorem encode_total (R : ℕ) (μ : Occ) :
    total (encode R μ) =
      total μ + 6*(level R μ:ℝ) + bill (level R μ) (charge μ) := by
  have add (μ ν : Occ) : total (μ+ν) = total μ + total ν := by
    simp [total,Multiset.map_add]
  rw [encode,add,reserve_total,add_assoc]

theorem level_of_lt {R : ℕ} {μ : Occ} (hr : size μ < R) : level R μ = R :=
  max_eq_left (Nat.succ_le_of_lt hr)

theorem encode_total_of_lt {R : ℕ} {μ : Occ} (hr : size μ < R) :
    total (encode R μ) - total μ - 6*(R:ℝ) = bill R (charge μ) := by
  rw [encode_total,level_of_lt hr]
  ring

theorem size_zero : size 0 = 0 := by
  simp [size,charge,width_zero,depth]

theorem size_single (k : Mode) : size {code k} = width k.1 := by
  simp [size,charge,depth]

theorem bill_zero (R : ℕ) : bill R 0 = 0 := by
  simp [bill,Real.sqrt_sq]

theorem total_zero (R : ℕ) (hr : 0 < R) : total (encode R 0) = 6*(R:ℝ) := by
  rw [encode_total,level_of_lt (size_zero.trans_lt hr)]
  simp [total,charge,bill_zero]

theorem total_single {R : ℕ} (k : Mode) (hr : width k.1 < R) :
    total (encode R {code k}) = omega k.1 + 6*(R:ℝ) + bill R k.1 := by
  rw [encode_total,level_of_lt ((size_single k).trans_lt hr)]
  simp [total,charge]

#print axioms omega_backward
#print axioms encode_total
#print axioms encode_total_of_lt
#print axioms total_zero
#print axioms total_single
end ADM.Slice.Tidal.Fock.Reserve
