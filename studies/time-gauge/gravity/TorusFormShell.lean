import TorusFormFinite
import ScaleTTUV

/-! # Neutral blocks and disjoint six-site frequency bands -/
noncomputable section
namespace ADM.Quantum.TorusForm
open Filter Set
open LatticeCharge (Site)
open TorusQuantum
open ScaleTT (waveSites waveSites_freq waveSites_disjoint widthConstant widthConstant_pos)
open scoped Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 990000

variable {S T : Finset Site} {N L n m : ℕ} {c : ℝ}

/-- The actual neutral occupation basis, independent of the width and of the
rate used in the dynamical model. L caps only the number of quanta. -/
def neutral (S : Finset Site) (L : ℕ) : Finset (Occ S) := by
  classical
  exact (Bargmann.cutoff (Mode S) L).filter fun μ => momentum μ = 0

abbrev Block (S : Finset Site) (L : ℕ) := ↥(neutral S L)

@[simp] theorem neutral_mem (μ : Occ S) :
    μ ∈ neutral S L ↔ μ.card ≤ L ∧ momentum μ = 0 := by
  classical
  simp [neutral]

def vac (S : Finset Site) (L : ℕ) : Block S L := ⟨0,by simp⟩

def freq : Mode S → ℝ := Sum.elim (fun _ => 0) (fun i => LatticeTT.freq i.1.val.1.val)

/-- Base cost one. The five homogeneous modes are assigned zero wave number. -/
def energy (μ : Occ S) : ℝ := 1 + (μ.map freq).sum

theorem energy_ge (μ : Occ S) : 1 ≤ energy μ := by
  apply le_add_of_nonneg_right
  apply Multiset.sum_nonneg
  intro x hx
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
  cases i with
  | inl i => exact le_rfl
  | inr i => exact (ScaleTT.pair_freq_pos i.1.val).le

@[simp] theorem energy_zero : energy (0 : Occ S) = 1 := by simp [energy]

def power (p : ℝ) (i : Block S L) : ℝ := energy i.val ^ p

theorem power_pos (p : ℝ) (i : Block S L) : 0 < power p i :=
  Real.rpow_pos_of_pos (zero_lt_one.trans_le (energy_ge i.val)) p

@[simp] theorem power_vac (p : ℝ) : power p (vac S L) = 1 := by
  change energy (0 : Occ S) ^ p = 1
  rw [energy_zero,Real.one_rpow]

def shell (n : ℕ) := waveSites (n+1) (Nat.succ_pos n)

def bands (N : ℕ) : Finset Site := (Finset.range N).biUnion shell

theorem shell_subset (hs : bands N ⊆ S) (i : Fin N) : shell i.val ⊆ S :=
  (Finset.subset_biUnion_of_mem shell (Finset.mem_range.mpr i.isLt)).trans hs

/-- Measures only a pair or triple of wave quanta supported on one shell. -/
def OnShell (n : ℕ) (μ : Occ S) : Prop :=
  (μ.card = 2 ∨ μ.card = 3) ∧
  ∀ i ∈ μ, ∃ j : ScaleTT.Mode S, i = Sum.inr j ∧ j.1.val ∈ shell n

theorem OnShell.ne_zero {μ : Occ S} (h : OnShell n μ) : μ ≠ 0 := by
  intro h0
  simpa [h0] using h.1

theorem OnShell.unique {μ : Occ S} (h : OnShell n μ) (h' : OnShell m μ) : n = m := by
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero h.ne_zero
  obtain ⟨j,rfl,hj⟩ := h.2 _ hi
  obtain ⟨k,hk,hk'⟩ := h'.2 _ hi
  obtain rfl := Sum.inr.inj hk
  by_contra he
  exact Finset.disjoint_left.mp
    (waveSites_disjoint (Nat.succ_pos n) (Nat.succ_pos m) (by omega)) hj hk'

theorem OnShell.energy_le {μ : Occ S} (h : OnShell n μ) :
    energy μ ≤ 16 * ((n:ℝ)+1) := by
  have hb : (μ.map freq).sum ≤ (μ.map freq).card • (5 * ((n:ℝ)+1)) := by
    apply Multiset.sum_le_card_nsmul
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨j,rfl,hj⟩ := h.2 _ hi
    simpa only [Nat.cast_succ] using (waveSites_freq (Nat.succ_pos n) hj).2
  rw [Multiset.card_map,nsmul_eq_mul] at hb
  unfold energy
  rcases h.1 with he|he <;> rw [he] at hb <;> norm_num at hb <;> linarith [Nat.cast_nonneg (α:=ℝ) n]

variable (b : ScaleTT.Frame) (ρ : Width) (hc : c ≠ 0) (r : ℝ)

def column (i : Block S L) : ℂ := globalMatrix b ρ hc S r i.val 0

/-- Definitional link to the physical block and its vacuum. -/
theorem column_model (i : Block S L) : column b ρ hc r i =
    (model b ρ hc S).block L r i ((model b ρ hc S).vacuum L) := rfl

theorem matched_triple (unit : ℝ) (hu : 0 < unit) (i : Block S L)
    (hi : column (ScaleTT.Frame.instant r unit hu) ρ hc r i ≠ 0)
    (hs : OnShell n i.val) : i.val.card = 3 := by
  rcases hs.1 with h|h
  · have hw : ∃ μ : ScaleTT.Occ S, i.val = μ.map Sum.inr := by
      obtain ⟨u,v,huv⟩ := Multiset.card_eq_two.mp h
      obtain ⟨a,ha,_⟩ := hs.2 u (by rw [huv]; simp)
      obtain ⟨d,hd,_⟩ := hs.2 v (by rw [huv]; simp)
      exact ⟨{a,d},by rw [huv,ha,hd]; rfl⟩
    obtain ⟨μ,hμ⟩ := hw
    rw [hμ,Multiset.card_map] at h
    let v := Classical.choice (LatticeChart.chart_exists S r hc)
    have he := global_wave (ScaleTT.Frame.instant r unit hu) ρ hc v μ 0
    rw [Multiset.map_zero,ScaleTT.matrix_low_instant _ _ v v.near.self_of_nhds μ h.le] at he
    exact (hi (by rw [column,hμ]; exact he)).elim
  · exact h

#print axioms OnShell.energy_le
#print axioms OnShell.unique
#print axioms column_model
#print axioms matched_triple

end ADM.Quantum.TorusForm
