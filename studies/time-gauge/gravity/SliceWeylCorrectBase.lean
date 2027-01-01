import SliceWeylPad
import SliceWeylExtrapolateTailBound

/-! # Neutral encoding with a selectable correction order and exact recovery. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal.Fock.Reserve
open WaveSharp (phase phase_norm phase_add phase_neg)
open Quantum.AntiWick.Infinite (neutral)
open scoped InnerProduct Real
set_option maxHeartbeats 1500000
set_option maxRecDepth 3200
open WaveSharp (Momentum)

def correct (m : ℕ) (s : Finset Momentum) (R : ℕ) (μ : Occ) :=
  encode R μ + pad m (level R μ) s (charge μ)

theorem correct_card (m : ℕ) (s : Finset Momentum) (R : ℕ) (μ : Occ) :
    (correct m s R μ).card = μ.card + (6 + padCount m s) := by
  rw [correct,Multiset.card_add,encode_card,pad_card,add_assoc]

theorem correct_charge (m : ℕ) (s : Finset Momentum) (R : ℕ) (μ : Occ) :
    charge (correct m s R μ) = 0 := by
  have add (μ ν : Occ) : charge (μ+ν) = charge μ + charge ν := by
    simp [charge,Multiset.map_add]
  rw [correct,add,encode_charge,pad_charge,zero_add]

theorem correct_zero (m : ℕ) (s : Finset Momentum) (R : ℕ) (μ : Occ) :
    HasZero (correct m s R μ) ↔ HasZero μ := by
  rw [← encode_hasZero R μ]
  constructor
  · rintro ⟨k,hk,hz⟩
    rcases Multiset.mem_add.mp hk with h|h
    · exact ⟨k,h,hz⟩
    · exact False.elim (pad_noZero m (level_pos R μ) s (charge μ) ⟨k,h,hz⟩)
  · rintro ⟨k,hk,hz⟩
    exact ⟨k,Multiset.mem_add.mpr (.inl hk),hz⟩

private theorem cut {m R L : ℕ} {s : Finset Momentum} {μ : Occ} (h : L ≤ level R μ) :
    (correct m s R μ).filter (fun k => width (code.symm k).1 < L) =
      μ.filter (fun k => width (code.symm k).1 < L) := by
  rw [correct,encode,Multiset.filter_add,Multiset.filter_add,
    Multiset.filter_eq_nil.mpr (fun _ hk => (h.trans (reserve_width R μ hk).ge).not_gt),
    Multiset.filter_eq_nil.mpr (fun _ hk => (h.trans (pad_width hk)).not_gt),add_zero,add_zero]

private theorem recover {m R : ℕ} {s : Finset Momentum} {μ ν : Occ}
    (h : level R μ ≤ level R ν) (e : correct m s R μ = correct m s R ν) : μ = ν := by
  have hc := congrArg Multiset.card e
  rw [correct_card,correct_card] at hc
  have hh := congrArg (Multiset.filter (fun k => width (code.symm k).1 < level R μ)) e
  rw [cut le_rfl,cut h,Multiset.filter_eq_self.mpr (fun _ hk => source_lt R hk)] at hh
  exact Multiset.eq_of_le_of_card_le (hh ▸ Multiset.filter_le _ _) (by omega)

theorem correct_injective (m : ℕ) (s : Finset Momentum) (R : ℕ) :
    Function.Injective (correct m s R) := by
  intro μ ν e
  rcases le_total (level R μ) (level R ν) with h|h
  · exact recover h e
  · exact (recover h e.symm).symm

#print axioms correct_card
#print axioms correct_charge
#print axioms correct_zero
#print axioms correct_injective

end Tidal.Fock.Reserve

end ADM.Slice
