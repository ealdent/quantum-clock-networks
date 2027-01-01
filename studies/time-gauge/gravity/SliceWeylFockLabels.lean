import SliceWeylFockFlow
import TorusAntiWickLattice

/-! # Signed radiative modes have the exact wave labels of the torus construction -/

noncomputable section
namespace ADM.Slice.Tidal.Fock
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open Scalar (omega)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.TensorForm (Forward Ray forward_ne forward_iff)
open Quantum.LatticeCharge (Site)
open Quantum.AntiWick.Infinite (component AllMode momentum supported)
abbrev WaveMode := Site × Bool

def waveLabel (i : WaveMode) : Mode :=
  (if i.2 then i.1.1.val else -i.1.1.val, i.1.2)

theorem label_ne (i : WaveMode) : (waveLabel i).1 ≠ 0 := by
  have h := forward_ne i.1.1.property
  rcases i with ⟨⟨p,c⟩,d⟩
  cases d <;> simp [waveLabel,h]

theorem label_injective : Function.Injective waveLabel := by
  rintro ⟨⟨p,i⟩,d⟩ ⟨⟨q,j⟩,e⟩ he
  cases d <;> cases e <;> simp only [waveLabel,Bool.false_eq_true,↓reduceIte,
    Prod.mk.injEq,neg_inj] at he
  · rw [show p = q from Subtype.ext he.1,he.2]
  · exact (Quantum.TensorForm.no_reverse q p he.1.symm).elim
  · exact (Quantum.TensorForm.no_reverse p q he.1).elim
  · rw [show p = q from Subtype.ext he.1,he.2]

theorem label_surjective (k : Mode) (hk : k.1 ≠ 0) : ∃ i, waveLabel i = k := by
  by_cases hp : Forward k.1
  · exact ⟨((⟨k.1,hp⟩,k.2),true),rfl⟩
  have hn := not_not.mp (mt (forward_iff hk).mpr hp)
  exact ⟨((⟨-k.1,hn⟩,k.2),false),by simp [waveLabel]⟩

def signed : WaveMode ≃ {k : Mode // k.1 ≠ 0} :=
  Equiv.ofBijective (fun i => ⟨waveLabel i,label_ne i⟩)
    ⟨fun _ _ h => label_injective (congrArg Subtype.val h),fun k => by
      obtain ⟨i,hi⟩ := label_surjective k.val k.property
      exact ⟨i,Subtype.ext hi⟩⟩

def encode : WaveMode ↪ Momentum :=
  ⟨fun i => code (waveLabel i),code.injective.comp label_injective⟩

@[simp] theorem decode_encode (i : WaveMode) : code.symm (encode i) = waveLabel i :=
  code.symm_apply_apply _

def slots (μ : Multiset WaveMode) : Occ := μ.map encode

theorem slots_injective : Function.Injective slots := Multiset.map_injective encode.injective

theorem slots_range (μ : Occ) : μ ∈ Set.range slots ↔ ¬HasZero μ := by
  constructor
  · rintro ⟨ν,rfl⟩ ⟨k,hk,h0⟩
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hk
    rw [decode_encode] at h0
    exact label_ne i h0
  · intro h
    refine supported μ encode fun k hk => ?_
    obtain ⟨i,hi⟩ := label_surjective (code.symm k) (fun hz => h ⟨k,hk,hz⟩)
    exact ⟨i,code.symm.injective ((decode_encode i).trans hi)⟩

theorem label_frequency (i : WaveMode) :
    omega (waveLabel i).1 = Quantum.LatticeTT.freq i.1.1.val := by
  rcases i with ⟨⟨p,c⟩,d⟩
  cases d <;> simp [waveLabel,omega,Quantum.LatticeTT.freq,Quantum.LatticeTT.freqSq]

theorem label_component (i : WaveMode) (j : Fin 3) :
    ((waveLabel i).1 j:ℝ) = Quantum.AntiWick.Infinite.component j (.inr i) := by
  rcases i with ⟨⟨p,c⟩,d⟩
  cases d <;> simp [waveLabel,Quantum.AntiWick.Infinite.component]

theorem slots_total (μ : Multiset WaveMode) :
    total (slots μ) = (μ.map fun i => Quantum.LatticeTT.freq i.1.1.val).sum := by
  simp only [slots,total,Multiset.map_map,Function.comp_def,decode_encode,label_frequency]

def allSlots (μ : Multiset WaveMode) : Multiset AllMode := μ.map Sum.inr

theorem slots_charge (μ : Multiset WaveMode) (j : Fin 3) :
    (charge (slots μ) j : ℝ) = momentum (allSlots μ) j := by
  induction μ using Multiset.induction_on with
  | empty => simp [slots,charge,momentum,allSlots]
  | cons k μ ih =>
    simp only [slots,allSlots,momentum,Multiset.map_cons,Multiset.sum_cons,charge_cons,
      Pi.add_apply,Int.cast_add,decode_encode,label_component] at ih ⊢
    rw [ih]

theorem slots_chargeless (μ : Multiset WaveMode) :
    charge (slots μ) = 0 ↔ momentum (allSlots μ) = 0 := by
  constructor
  · intro h
    funext i
    rw [← slots_charge,h]
    simp
  · intro h
    funext i
    have e := slots_charge μ i
    rw [h,Pi.zero_apply] at e
    exact Int.cast_eq_zero.mp e

#print axioms signed
#print axioms slots_range
#print axioms slots_total
#print axioms slots_chargeless
end ADM.Slice.Tidal.Fock
