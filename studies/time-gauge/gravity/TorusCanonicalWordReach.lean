import TorusCanonicalWordBase
/-! # Compact reachable sets at finite pulse depth -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index probeFactor)
open ADM.Slice.GraphFlux.ProperNormal.Horizon
open ADM.Slice.Pointer (Ports Gate)
open ADM.Slice.Block (join)
open Fock.Lift (Reserve)
open Pair.Sample (IsPOVM ev)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1000000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C h : ℝ} {P : Apparatus ρ w D}
  {N : ℝ → ℕ} {n m : ℕ} {b : Trial} {α : ℝ} {β : ScaleTT.Frame}
  {l v : Word}


/-- Largest absolute command in either calibrated direction. -/
def peak : Word → ℝ
  | .nil => 0
  | .a r l | .b r l => max |r| (peak l)

theorem peak_le (l : Word) : peak l ≤ 1 ↔ l.Bounded := by
  induction l with
  | nil => simp [peak,Word.Bounded]
  | a _ _ ih | b _ _ ih => simp only [peak,max_le_iff,ih,Word.Bounded]

theorem extend {m : ℕ} (hl : l.length ≤ m + 1) (hp : peak l ≤ C) :
    l = .nil ∨ ∃ j : Bool, ∃ r : ℝ, ∃ v : Word,
    l = step j r v ∧ |r| ≤ C ∧ v.length ≤ m ∧ peak v ≤ C := by
  cases l with
  | nil => exact .inl rfl
  | a r l => exact .inr ⟨true,r,l,rfl,(max_le_iff.mp hp).1,
      Nat.le_of_succ_le_succ hl,(max_le_iff.mp hp).2⟩
  | b r l => exact .inr ⟨false,r,l,rfl,(max_le_iff.mp hp).1,
      Nat.le_of_succ_le_succ hl,(max_le_iff.mp hp).2⟩

def scale (b : Trial) (C : ℝ) := |C| * (1 + |b.strength|)

theorem scale_bound (b : Trial) (j : Bool) {r : ℝ} (hr : |r| ≤ C) :
    |strength b j r| ≤ scale b C := by
  have hc := hr.trans (le_abs_self C)
  cases j
  · change |r / probeFactor b.index| ≤ _
    rw [div_eq_mul_inv,abs_mul,scale]
    exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left one_pos.le) (abs_nonneg _))
  change |r / 16| ≤ _
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 16),scale]
  exact (div_le_self (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 16)).trans
    (hc.trans (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _))))

/-- A single compact set contains the inputs to all pulses at this depth,
including all real commands in the allowed interval. -/
theorem reachable (b : Trial) (hK : IsCompact K) (m : ℕ) (C : ℝ) :
    ∃ Y : Set Fock.Space, IsCompact Y ∧ ∀ x ∈ K, ∀ l : Word,
      l.length ≤ m → peak l ≤ C → l.play (pair b) x ∈ Y := by
  induction m with
  | zero =>
    refine ⟨K,hK,?_⟩
    intro x hx l hl _
    cases l with
    | nil => exact hx
    | a _ _ | b _ _ => simp [Word.length] at hl
  | succ m ih =>
    obtain ⟨Y,hY,hy⟩ := ih
    let Z := Set.Icc (-scale b C) (scale b C) ×ˢ Y
    have hZ : IsCompact Z := isCompact_Icc.prod hY
    let take (q : Source) : ℝ × Fock.Space → Fock.Space := fun p => q.ideal p.1 p.2
    refine ⟨K ∪ (take b.detector '' Z ∪ take b.standard '' Z),
      hK.union ((hZ.image b.detector.ideal_joint).union (hZ.image b.standard.ideal_joint)),?_⟩
    intro x hx l hl hp
    rcases extend hl hp with rfl|⟨j,r,v,rfl,hr,hv,hp⟩
    · exact .inl hx
    rw [step_target,ContinuousLinearMap.mul_apply]
    have hd : (strength b j r,v.play (pair b) x) ∈ Z :=
      ⟨abs_le.mp (scale_bound b j hr),hy x hx v hv hp⟩
    right
    cases j
    · exact .inr ⟨_,hd,rfl⟩
    exact .inl ⟨_,hd,rfl⟩

#print axioms peak_le
#print axioms extend
#print axioms scale_bound
#print axioms reachable

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
