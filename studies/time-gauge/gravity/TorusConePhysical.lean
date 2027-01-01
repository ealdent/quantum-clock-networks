import TorusConeTriangle
import TorusForm

/-! # Distinct physical states detected by the matched triangle estimate -/
noncomputable section
namespace ADM.Quantum.TorusCone
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open LatticeTT (freq TT tensor pol projectTT)
open TensorForm (Ray Forward forward_ne)
open ScaleTT (waveTrace waveMomentum)
open LatticeReduced (kineticCubic curvatureCubic dual stiffness)
open EinsteinVertex (vertex angular k₁ k₂ k₃ A₁ A₂ A₃ tt₁ tt₂ tt₃)
open scoped Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000

open TorusQuantum (Occ wave wave_card pure_wave global_sector model momentum momentum_zero Width)
open TorusForm (Block neutral_mem energy energy_ge column power power_pos mass)
variable {S : Finset Site} {c r L : ℝ} {J : ℕ}

/-- Three wave particles, with no excitations in the five shear modes. -/
def Pure (ν : Occ S) : Prop := ∃ μ : ScaleTT.Occ S, ν = wave μ ∧ μ.card = 3

theorem Pure.card {ν : Occ S} (h : Pure ν) : ν.card = 3 := by
  obtain ⟨μ,rfl,hμ⟩ := h
  exact (wave_card μ).trans hμ

def Triangle.Located (T : Triangle L) (ν : Occ S) : Prop :=
  ∃ μ : ScaleTT.Occ S, ν = wave μ ∧ T.Occupied μ

variable {T U : Triangle L} {ν : Occ S}

theorem Triangle.Located.pure (h : T.Located ν) : Pure ν := by
  obtain ⟨μ,rfl,i,j,k,rfl,_⟩ := h
  exact ⟨_,rfl,rfl⟩

private def point : TorusQuantum.Mode S → Wave :=
  Sum.elim (fun _ => 0) (fun i => i.1.val.1.val)

private theorem image (h : T.Located ν) :
    ν.map point = ↑[T.a.val,T.b.val,T.d.val] := by
  obtain ⟨μ,rfl,i,j,k,rfl,h₁,h₂,h₃⟩ := h
  rw [← h₁,← h₂,← h₃]
  rfl

theorem recover (a : T.Located ν) (b : U.Located ν) :
    T.a.val = U.a.val ∧ T.b.val = U.b.val := by
  have inc (x : Wave) (hx : x ∈ ν.map point) :
      x = U.a.val ∨ x = U.b.val ∨ x = U.d.val := by
    rw [image b] at hx
    simpa using hx
  constructor
  · rcases inc T.a.val (by rw [image a]; simp) with e | e | e
    · exact e
    · exact ((T.x.2.trans U.y.1).ne (congrArg freq e)).elim
    · exact ((T.x.2.trans (U.y.1.trans (U.y.2.trans U.z.1))).ne (congrArg freq e)).elim
  · rcases inc T.b.val (by rw [image a]; simp) with e | e | e
    · exact ((U.x.2.trans T.y.1).ne (congrArg freq e.symm)).elim
    · exact e
    · exact ((T.y.2.trans U.z.1).ne (congrArg freq e)).elim

theorem Triangle.Located.band (h : T.Located ν) (hL : 1 ≤ L) :
    10*L ≤ energy ν ∧ energy ν < 15*L := by
  obtain ⟨μ,rfl,i,j,k,rfl,h₁,h₂,h₃⟩ := h
  simp only [energy,wave,Multiset.map_coe,List.map_cons,List.map_nil,Multiset.sum_coe,
    List.sum_cons,List.sum_nil,add_zero]
  change 10*L ≤ 1 + (freq i.1.val.1.val + (freq j.1.val.1.val + freq k.1.val.1.val)) ∧
    1 + (freq i.1.val.1.val + (freq j.1.val.1.val + freq k.1.val.1.val)) < 15*L
  rw [h₁,h₂,h₃]
  change 10*L ≤ 1 + (freq T.a.val + (freq T.b.val + freq (T.a.val+T.b.val))) ∧
    1 + (freq T.a.val + (freq T.b.val + freq (T.a.val+T.b.val))) < 15*L
  constructor <;> linarith [T.x.1,T.x.2,T.y.1,T.y.2,T.z.1,T.z.2]

theorem Triangle.neutral_entry (T : Triangle L) (hS : T.sites ⊆ S) (hL : 0 < L)
    (hJ : 3 ≤ J) (b : ScaleTT.Frame) (ρ : Width) (hc : c ≠ 0) (hw : Matched b r S) :
    ∃ i : Block S J, T.Located i.val ∧ growth r b.unit * L ≤ ‖column b ρ hc r i‖^2 := by
  let u := Classical.choice (LatticeChart.chart_exists S r hc)
  obtain ⟨μ,hμ,he⟩ := T.entry hS b u hL u.near.self_of_nhds hw
  rw [← pure_wave b ρ hc] at he
  have hl : T.Located (wave μ) := ⟨μ,rfl,hμ⟩
  have hp : 0 < ‖(model b ρ hc S).H r (wave μ) 0‖^2 :=
    (mul_pos (growth_pos r b.unit b.positive) hL).trans_le he
  have hn : (model b ρ hc S).H r (wave μ) 0 ≠ 0 := by
    intro h0
    simp [h0] at hp
  have hq : momentum (wave μ) = 0 := (global_sector b ρ hc S r _ _ hn).trans momentum_zero
  exact ⟨⟨wave μ,(neutral_mem _).mpr ⟨hl.pure.card.le.trans hJ,hq⟩⟩,hl,he⟩

#print axioms recover
#print axioms Triangle.Located.band
#print axioms Triangle.neutral_entry

end ADM.Quantum.TorusCone
