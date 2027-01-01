import TorusOrbitBoundMix

/-! # A finite smooth minimum with no loss in tangent transport -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open Real (exp log)
open AntiWick.Infinite (embed)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A ε η δ b t : ℝ} {R S : Finset Site}


def Trial.Safe (B : Trial T R) (D C ε : ℝ) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) :=
  ∀ t (ht : |t| ≤ T) z, TangentBound D C ε ε (B.sample t z) (B.total β ρ w ht z)

theorem TangentBound.weaken {x y k : ℝ}
    (h : TangentBound D C ε η x k) (hc : 0 ≤ C) {ε' η' : ℝ}
    (hx : x+ε ≤ y+ε') (hk : η ≤ η') : TangentBound D C ε' η' y k := by
  intro r hr hu
  exact (h r hr hu).trans (add_le_add (mul_le_mul_of_nonneg_left hx (tilt_nonneg hc hr hu))
    (add_le_add_left hk _))

theorem Trial.Safe.smaller {P Q : Trial T R} (hP : P.Safe D C ε β ρ w)
    (hQ : Q.Safe D C ε β ρ w) (hc : 0 ≤ C) (hd : 0 < δ) :
    (Trial.smaller hd P Q).Safe D C ε β ρ w := by
  intro t ht z r hr hu
  rw [Trial.smaller_total]
  refine (share_error hd _ _ (hP t ht z r hr hu) (hQ t ht z r hr hu)).trans ?_
  change _ ≤ _ * (soft δ (P.sample t z) (Q.sample t z) + ε) + _
  have h := mul_le_mul_of_nonneg_left (share_below hd (P.sample t z) (Q.sample t z))
    (tilt_nonneg hc hr hu)
  linarith only [h]

/-- At every point the test is above some input, and no more than δ above
any input. No optimizer is chosen in its definition or its transport. -/
theorem finite_minimum {ι : Type} (P : ι → Trial T R) {S : Finset ι} (hs : S.Nonempty)
    (hc : 0 ≤ C) (hp : ∀ i, (P i).Safe D C ε β ρ w) (hd : 0 < δ) :
    ∃ B : Trial T R, B.Safe D C ε β ρ w ∧ ∀ t z,
      (∀ i ∈ S, B.sample t z ≤ (P i).sample t z + δ) ∧
      (∃ i ∈ S, (P i).sample t z ≤ B.sample t z) := by
  classical
  induction S using Finset.induction_on generalizing δ with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert i S _ ih =>
    by_cases hS : S.Nonempty
    case neg =>
      rw [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.insert_empty]
      refine ⟨P i,hp i,fun _ _ => ⟨?_,i,Finset.mem_singleton_self _,le_rfl⟩⟩
      intro j hj
      rw [Finset.mem_singleton.mp hj]
      exact le_add_of_nonneg_right hd.le
    have he := half_pos hd
    obtain ⟨B,hB,h⟩ := ih hS he
    refine ⟨Trial.smaller he (P i) B,(hp i).smaller hB hc he,fun t z => ?_⟩
    have hq : (Trial.smaller he (P i) B).sample t z =
      soft (δ/2) ((P i).sample t z) (B.sample t z) := rfl
    rw [hq]
    obtain ⟨hl,hu⟩ := soft_window he ((P i).sample t z) (B.sample t z)
    constructor
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hjs
      · exact hu.trans (add_le_add (min_le_left _ _) (half_le_self hd.le))
      have hk := (h t z).1 j hjs
      linarith only [hu,hk,min_le_right ((P i).sample t z) (B.sample t z)]
    · rcases min_le_iff.mp hl with hi|h'
      · exact ⟨i,Finset.mem_insert_self _ _,hi⟩
      obtain ⟨j,hj,hk⟩ := (h t z).2
      exact ⟨j,Finset.mem_insert_of_mem hj,hk.trans h'⟩

#print axioms finite_minimum
end ADM.Quantum.Osgood
