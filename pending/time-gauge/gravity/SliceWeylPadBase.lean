import SliceWeylExtrapolate

/-! # Neutral groups implementing signed extrapolation weights -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Reserve
open Filter WaveSharp
open Scalar (omega)
open scoped Real Topology
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000

namespace Pad

/-- For the selected letter remove positive-weight tilts and insert negative-weight tilts.
For every other letter keep the baseline choice. -/
def entry (w n : ℤ) (active : Prop) [Decidable active] : ℤ :=
  if active then (if 0 ≤ w then 0 else n) else (if 0 ≤ w then n else 0)

/-- Each copy has two compensator pairs of opposite charge and identical energy. -/
def copies (L : ℕ) (j : Fin 3) (w n : ℤ) (active : Prop) [Decidable active] : Occ :=
  let q := entry w n active
  w.natAbs • (pair L j q + pair L j (-q))

def blocks (m R : ℕ) (s : Finset Momentum) (f : Momentum → Prop) [DecidablePred f] : Occ :=
  ∑ D ∈ s, ∑ j : Fin 3, ∑ i ∈ Finset.range m,
    copies (spacing m / (i+1) * R) j (weights m (spacing m) (i+1)) (D j) (f D)

def charges : Occ →+ Momentum :=
  ⟨⟨charge,by simp [charge]⟩,by intro μ ν; simp [charge,Multiset.map_add]⟩

def energy : Occ →+ ℝ :=
  ⟨⟨total,by simp [total]⟩,by intro μ ν; simp [total,Multiset.map_add]⟩

theorem copies_charge (L : ℕ) (j : Fin 3) (w n : ℤ) (active : Prop) [Decidable active] :
    charges (copies L j w n active) = 0 := by
  have hp (q : ℤ) : charges (pair L j q) = -Pi.single j q := pair_charge _ _ _
  have e (q : ℤ) : -Pi.single j q + -Pi.single j (-q) = (0:Momentum) := by
    funext i
    by_cases h : i = j
    · subst i; simp
    · simp [Pi.single_eq_of_ne h]
  simp only [copies,map_nsmul,map_add,hp,e,smul_zero]

theorem copies_card (L : ℕ) (j : Fin 3) (w n : ℤ) (active : Prop) [Decidable active] :
    (copies L j w n active).card = w.natAbs * 4 := by
  simp [copies,pair,Multiset.card_nsmul]

theorem pair_width {L : ℕ} {j : Fin 3} {n : ℤ} {k : Momentum} (hk : k ∈ pair L j n) :
    L ≤ width (code.symm k).1 := by
  rcases Multiset.mem_add.mp hk with h|h
  · rw [Multiset.mem_singleton.mp h,code.symm_apply_apply]
    exact (width_forward _ _).symm.le
  · rw [Multiset.mem_singleton.mp h,code.symm_apply_apply]
    simpa [backward,forward,Pi.single_eq_of_ne (next_ne j)] using
      component_le (backward L j n) (j+1)

theorem copies_width {L : ℕ} {j : Fin 3} {w n : ℤ} {active : Prop} [Decidable active]
    {k : Momentum} (hk : k ∈ copies L j w n active) : L ≤ width (code.symm k).1 := by
  rcases Multiset.mem_add.mp (Multiset.mem_of_mem_nsmul hk) with h|h <;> exact pair_width h

end Pad

/-- One finite family of reference occupations for a prescribed alphabet of charges. -/
def pad (m R : ℕ) (s : Finset Momentum) (P : Momentum) : Occ :=
  Pad.blocks m R s (fun D => D = P)

/-- The total of an actual occupation in which no letter is selected. -/
def basePad (m R : ℕ) (s : Finset Momentum) : ℝ :=
  total (Pad.blocks m R s (fun _ => False))

def padCount (m : ℕ) (s : Finset Momentum) : ℕ :=
  s.card * (3 * ∑ i ∈ Finset.range m, (weights m (spacing m) (i+1)).natAbs * 4)

def padCorrection (m R : ℕ) (P : Momentum) : ℝ :=
  ∑ j : Fin 3, ∑ i ∈ Finset.range m,
    2*(weights m (spacing m) (i+1) : ℝ) *
      (Real.sqrt (((spacing m / (i+1) * R : ℕ):ℝ)^2 + (P j:ℝ)^2)
        - ((spacing m / (i+1) * R : ℕ):ℝ))

theorem pad_charge (m R : ℕ) (s : Finset Momentum) (P : Momentum) :
    charge (pad m R s P) = 0 := by
  change Pad.charges _ = _
  simp [pad,Pad.blocks,map_sum,Pad.copies_charge]

theorem pad_card (m R : ℕ) (s : Finset Momentum) (P : Momentum) :
    (pad m R s P).card = padCount m s := by
  simp [pad,Pad.blocks,Multiset.card_sum,Pad.copies_card,padCount]

theorem pad_width {m R : ℕ} {s : Finset Momentum} {P k : Momentum}
    (hk : k ∈ pad m R s P) : R ≤ width (code.symm k).1 := by
  obtain ⟨D,_,hD⟩ := Multiset.mem_sum.mp hk
  obtain ⟨j,_,hj⟩ := Multiset.mem_sum.mp hD
  obtain ⟨i,hi,h⟩ := Multiset.mem_sum.mp hj
  have hq : 0 < spacing m / (i+1) := Nat.div_pos
    (Nat.succ_le_of_lt ((Finset.mem_range.mp hi).trans (spacing_gt m))) (Nat.succ_pos _)
  exact (Nat.le_mul_of_pos_left _ hq).trans (Pad.copies_width h)

theorem pad_noZero (m : ℕ) {R : ℕ} (hr : 0 < R) (s : Finset Momentum) (P : Momentum) :
    ¬HasZero (pad m R s P) := by
  rintro ⟨k,hk,h0⟩
  have he := pad_width hk
  rw [h0,width_zero] at he
  exact hr.not_ge he

#print axioms pad_charge
#print axioms pad_card
#print axioms pad_width
#print axioms pad_noZero
end ADM.Slice.Tidal.Fock.Reserve
