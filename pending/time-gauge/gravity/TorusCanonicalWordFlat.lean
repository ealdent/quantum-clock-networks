import TorusCanonicalWordJointUniform
/-! # A single Fourier box covers all horizontal epochs of a fixed menu -/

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


open ADM.Slice.GraphFlux (Label creator_val amplitude_bound weighted_mode flat flat_space
  gate gate_apply pencil_apply cross inverseAt inverseAt_eq solve_gate twiceAdvance advance
  energyRoot flux density_gate conformal)
open HJ.Flow (hubble)

private theorem horizontal_gate (t : ℝ) (F : Data) : ADM.Slice.GraphFlux.gate (ADM.Slice.GraphFlux.flat t) F = F := by
  have hc (A : Tensor R) : ADM.Slice.GraphFlux.cross 0 A = 0 := by
    funext i j
    fin_cases i <;> simp [ADM.Slice.GraphFlux.cross]
  simp [gate_apply,flat_normal,pencil_apply,hc]

theorem horizontal_inverse (t : ℝ) (F : Data) : ADM.Slice.GraphFlux.inverseAt (ADM.Slice.GraphFlux.flat t) F = F := by
  rw [inverseAt_eq (flat_space _)]
  simpa only [horizontal_gate] using solve_gate (flat_space t) F

private def cost (T : R) (F : Data) :=
  4 * energyRoot T ((twiceAdvance T)^[3] F)

private theorem cost_flat (t : ℝ) (F : Data) : cost (ADM.Slice.GraphFlux.flat t) F = cost (ADM.Slice.GraphFlux.flat 0) F := by
  have eq : twiceAdvance (ADM.Slice.GraphFlux.flat t) = twiceAdvance (ADM.Slice.GraphFlux.flat 0) := by
    funext A
    simp only [twiceAdvance,ADM.Slice.GraphFlux.advance,horizontal_inverse]
  simp only [cost,eq,energyRoot,ADM.Slice.GraphFlux.flux,density_gate,horizontal_gate]

private theorem cost_bound (q : Source) (k : Fock.Mode) :
    ‖q.array k‖ ≤ cost q.T q.F * decay k := by
  revert k
  rintro ⟨k,i⟩
  by_cases hk : k = 0
  · subst k; rw [q.zero]; simp [decay]
  let m : Label := ⟨(k,i),hk⟩
  change ‖ADM.Slice.GraphFlux.creator q.T q.F m.val‖ ≤ _ * decay (k,i)
  rw [creator_val,decay,if_neg hk]
  exact amplitude_bound (a:=fun j => ADM.Slice.GraphFlux.coefficient q.T j q.F)
    (weighted_mode q.space 3 q.F) m

theorem horizontal_box (F : Data) :
    ∃ m : ℕ, ∀ q : Source, (∃ r : ℝ, q.T = ADM.Slice.GraphFlux.flat r) → q.F = F → InBox m q := by
  obtain ⟨m,hm⟩ := exists_nat_gt (cost (ADM.Slice.GraphFlux.flat 0) F)
  refine ⟨m,?_⟩
  rintro q ⟨r,hr⟩ hf
  refine ⟨fun k => ⟨q.array k,?_⟩,rfl⟩
  rw [_root_.Metric.mem_closedBall,dist_zero_right]
  refine (cost_bound q k).trans (mul_le_mul_of_nonneg_right ?_ (decay_nonneg _))
  rw [hr,hf,cost_flat]
  exact hm.le

variable {c₀ : ℝ} {V : R}

theorem hypothesis_box (hc : 0 < hubble c₀) (k : Spacelike V) (q : Menu c₀) (C : ℝ) :
    ∃ m : ℕ, ∃ L : ℝ, ∀ t : ℝ, Fits m C L (hypothesis hc k t q) := by
  obtain ⟨n,hn⟩ := horizontal_box (q.val.target c₀ (ADM.Slice.GraphFlux.flat 0)).2
  obtain ⟨m,hm⟩ := (exhausted (hypothesis hc k 0 q).standard).exists
  refine ⟨max m n,scale (hypothesis hc k 0 q) C,?_⟩
  intro t
  have he : (hypothesis hc k t q).standard = (hypothesis hc k 0 q).standard := by
    simp only [Trial.standard,hypothesis,Trial.ofGraph]
  have hl : scale (hypothesis hc k t q) C = scale (hypothesis hc k 0 q) C := by
    simp only [scale,Trial.strength,hypothesis,Trial.ofGraph]
  have hT : ∃ r : ℝ, (hypothesis hc k t q).detector.T = ADM.Slice.GraphFlux.flat r := by
    simp only [Trial.detector,hypothesis,Trial.ofGraph,flat_conformal,flat_target hc]
    exact ⟨_,rfl⟩
  have hF : (hypothesis hc k t q).detector.F =
      (q.val.target c₀ (ADM.Slice.GraphFlux.flat 0)).2 := by
    simp only [Trial.detector,hypothesis,Trial.ofGraph,flat_conformal,flat_target hc,horizontal_inverse]
  have hd := hn (hypothesis hc k t q).detector hT hF
  refine ⟨?_,hl.le⟩
  intro j
  cases j
  · simp only [source,Bool.false_eq_true,if_false,he]
    exact inBox_mono hm (le_max_left m n)
  simp only [source,if_true]
  exact inBox_mono hd (le_max_right m n)

#print axioms hypothesis_box
#print axioms horizontal_inverse
#print axioms horizontal_box

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
