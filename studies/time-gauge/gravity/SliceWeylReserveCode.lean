import SliceWeylReserveBase

/-! # Exact neutral charge and a common decoder for every reserve size -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Reserve
open Filter WaveSharp
open Scalar (omega)
open scoped Real Topology
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000

theorem reserve_width (R : ℕ) (μ : Occ) {k : Momentum}
    (hk : k ∈ reserve (level R μ) (charge μ)) : width (code.symm k).1 = level R μ := by
  obtain ⟨i,_,hi⟩ := Multiset.mem_sum.mp hk
  rcases Multiset.mem_add.mp hi with hi|hi
  · rw [Multiset.mem_singleton.mp hi,code.symm_apply_apply]
    exact width_forward _ _
  · rw [Multiset.mem_singleton.mp hi,code.symm_apply_apply]
    exact width_backward _ (charge_lt R μ i).le

theorem reserve_noZero (R : ℕ) (μ : Occ) :
    ¬HasZero (reserve (level R μ) (charge μ)) := by
  rintro ⟨k,hk,hz⟩
  have he := reserve_width R μ hk
  rw [hz,width_zero] at he
  exact (level_pos R μ).ne he

theorem depth_encode (R : ℕ) (μ : Occ) : depth (encode R μ) = level R μ := by
  apply le_antisymm
  · apply depth_le
    intro k hk
    rcases Multiset.mem_add.mp hk with h|h
    · exact (source_lt R h).le
    · exact (reserve_width R μ h).le
  · have hm : code (forward (level R μ) 0,0) ∈ encode R μ := by
      apply Multiset.mem_add.mpr
      right
      exact Multiset.mem_sum.mpr ⟨0,Finset.mem_univ _,Multiset.mem_add.mpr
        (.inl (Multiset.mem_singleton.mpr rfl))⟩
    simpa only [code.symm_apply_apply,width_forward] using width_le_depth hm

theorem decode_encode (R : ℕ) (μ : Occ) : decode (encode R μ) = μ := by
  unfold decode
  simp only [depth_encode]
  rw [encode,Multiset.filter_add,Multiset.filter_eq_self.mpr (fun _ h => source_lt R h),
    Multiset.filter_eq_nil.mpr,add_zero]
  intro k hk
  exact (reserve_width R μ hk).not_lt

theorem encode_injective (R : ℕ) : Function.Injective (encode R) :=
  Function.LeftInverse.injective (decode_encode R)

theorem encode_hasZero (R : ℕ) (μ : Occ) : HasZero (encode R μ) ↔ HasZero μ := by
  constructor
  · rintro ⟨k,hk,hz⟩
    rcases Multiset.mem_add.mp hk with h|h
    · exact ⟨k,h,hz⟩
    · exact False.elim (reserve_noZero R μ ⟨k,h,hz⟩)
  · rintro ⟨k,hk,hz⟩
    exact ⟨k,Multiset.mem_add.mpr (.inl hk),hz⟩

theorem reserve_card (L : ℕ) (P : Momentum) : (reserve L P).card = 6 := by
  simp [reserve,Multiset.card_sum,pair]

theorem encode_card (R : ℕ) (μ : Occ) : (encode R μ).card = μ.card + 6 := by
  rw [encode,Multiset.card_add,reserve_card]

theorem pair_charge (L : ℕ) (i : Fin 3) (n : ℤ) :
    charge (pair L i n) = -Pi.single i n := by
  simp only [charge,pair,Multiset.map_add,Multiset.map_singleton,Multiset.sum_add,
    Multiset.sum_singleton,code.symm_apply_apply,backward]
  abel

theorem reserve_charge (L : ℕ) (P : Momentum) : charge (reserve L P) = -P := by
  let c : Occ →+ Momentum :=
    ⟨⟨charge,by simp [charge]⟩,by intro x y; simp [charge,Multiset.map_add]⟩
  change c (∑ i, pair L i (P i)) = -P
  rw [map_sum]
  change ∑ i, charge (pair L i (P i)) = -P
  funext j
  simp [Finset.sum_apply,pair_charge,Pi.single_apply]

theorem encode_charge (R : ℕ) (μ : Occ) : charge (encode R μ) = 0 := by
  have add (μ ν : Occ) : charge (μ+ν) = charge μ + charge ν := by
    simp [charge,Multiset.map_add]
  rw [encode,add,reserve_charge,add_neg_cancel]

#print axioms decode_encode
#print axioms encode_injective
#print axioms encode_hasZero
#print axioms encode_card
#print axioms encode_charge
end ADM.Slice.Tidal.Fock.Reserve
