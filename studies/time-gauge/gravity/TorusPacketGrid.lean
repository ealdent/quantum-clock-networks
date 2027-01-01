import TorusPacketFinite

/-! # Integer charge correction on the actual signed mode lattice -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


/-- Net translation charge over a complete finite section. -/
def drift (α : Labels) (S : Finset Site) (j : I) : ℝ :=
  ∑ i : Mode S, ‖α (embed S i)‖^2 * TorusQuantum.component j i

/-- Pairing the two signs precedes summation. -/
def paired (α : Labels) (j : I) (i : Site) : ℝ :=
  (‖α (.inr (i,true))‖^2 - ‖α (.inr (i,false))‖^2) * (i.1.val j : ℝ)

theorem drift_eq (α : Labels) (S : Finset Site) (j : I) :
    drift α S j = ∑ i ∈ S, paired α j i := by
  rw [drift,Fintype.sum_sum_type,Fintype.sum_prod_type,
    ← Finset.sum_attach S (paired α j)]
  simp [paired,TorusQuantum.component,ScaleTT.component,add_mul,sub_eq_add_neg]

def Balanced (α : Labels) : Prop := ∀ j : I, HasSum (paired α j) 0

theorem Balanced.drift_zero {α : Labels} (ha : Balanced α) (j : I) :
    Tendsto (fun S => drift α S j) atTop (𝓝 0) := by
  simp_rw [drift_eq]
  exact ha j

/-- First polarization of each coordinate axis. Both signs are available. -/
def axis (j : I) : Site :=
  (⟨fun k => if k = j then 1 else 0, by unfold TensorForm.Forward; fin_cases j <;> decide⟩,0)

def HasAxes (S : Finset Site) : Prop := ∀ j : I, axis j ∈ S

def ax (hS : HasAxes S) (j : I) (b : Bool) : Mode S := .inr (⟨axis j,hS j⟩,b)

def charge (S : Finset Site) (j : I) : Occ S →+ ℤ where
  toFun μ := (μ.map (Sum.elim (fun _ => 0) fun i : ↥S × Bool =>
    if i.2 then i.1.val.1.val j else -i.1.val.1.val j)).sum
  map_zero' := by simp
  map_add' := by intros; simp

@[simp] theorem charge_cast (j : I) (μ : Occ S) :
    (charge S j μ : ℝ) = TorusQuantum.momentum μ j := by
  induction μ using Multiset.induction_on with
  | empty => simp [charge,TorusQuantum.momentum]
  | cons a μ ih =>
    cases a with
    | inl i => simpa [charge,TorusQuantum.momentum,TorusQuantum.component] using ih
    | inr i =>
      simp [charge,TorusQuantum.momentum,TorusQuantum.component,ScaleTT.component] at ih ⊢
      rw [ih]

theorem charge_ax (hS : HasAxes S) (j k : I) (b : Bool) :
    charge S j {ax hS k b} = if j = k then (if b then 1 else -1) else 0 := by
  by_cases hj : j = k <;> simp [charge,ax,axis,hj]

/-- Cancel each signed defect by adding particles, even on an empty axis. -/
def repair (hS : HasAxes S) (d : I → ℤ) : Occ S :=
  ∑ j : I, (d j).natAbs • ({ax hS j (decide (d j < 0))} : Occ S)

theorem charge_repair (hS : HasAxes S) (d : I → ℤ) (j : I) :
    charge S j (repair hS d) = -d j := by
  simp only [repair,map_sum,map_nsmul,charge_ax,nsmul_eq_mul]
  rw [Finset.sum_eq_single j]
  · by_cases hd : d j < 0
    · simp [hd,abs_of_neg hd]
    · simp [hd,abs_of_nonneg (le_of_not_gt hd)]
  · intro k _ hkj
    simp [Ne.symm hkj]
  · simp

theorem count_additive {ι : Type} (X : Finset ι) (f : ι → Occ S) (i : Mode S) :
    Multiset.count i (∑ j ∈ X, f j) = ∑ j ∈ X, (f j).count i :=
  Multiset.count_sum (m:=X.val) (f:=f) (a:=i)

theorem count_repair (hS : HasAxes S) (d : I → ℤ) (i : Mode S) :
    (repair hS d).count i ≤ ∑ j : I, (d j).natAbs := by
  rw [repair,count_additive]
  apply Finset.sum_le_sum
  intro j _
  rw [Multiset.count_nsmul,Multiset.count_singleton]
  split <;> simp

def rounded (z : Mode S → ℂ) (q : ℕ) (i : Mode S) : ℕ :=
  ⌊(q:ℝ) * ‖z i‖^2⌋₊

def raw (z : Mode S → ℂ) (q : ℕ) : Occ S :=
  ∑ i, rounded z q i • ({i} : Occ S)

@[simp] theorem count_raw (z : Mode S → ℂ) (q : ℕ) (i : Mode S) :
    (raw z q).count i = rounded z q i := by
  rw [raw,count_additive,Finset.sum_eq_single i]
  · simp [Multiset.count_nsmul]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

def defect (z : Mode S → ℂ) (q : ℕ) (j : I) : ℤ := charge S j (raw z q)

def corrected (hS : HasAxes S) (z : Mode S → ℂ) (q : ℕ) : Occ S :=
  raw z q + repair hS (defect z q)

theorem corrected_neutral (hS : HasAxes S) (z : Mode S → ℂ) (q : ℕ) :
    TorusQuantum.momentum (corrected hS z q) = 0 := by
  funext j
  rw [← charge_cast,corrected,map_add,charge_repair,defect,add_neg_cancel,Int.cast_zero]
  rfl

#print axioms drift_eq
#print axioms corrected_neutral
#print axioms count_repair

end ADM.Quantum.AntiWick.Infinite.Packet
