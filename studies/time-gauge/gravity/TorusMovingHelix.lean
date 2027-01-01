import TorusMovingHelixSpeed
import TorusHelix

/-! # A moving Einstein vacuum segment at arbitrarily small nonzero kick -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site idx)
open TorusAtlas (Atlas Ball Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window Slots slots domain domain_iff compact compactSet mem_compactSet)
open Osgood
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε D B L C t E K : ℝ} {u : Atlas s c} {w : Window u a}
  {d d₀ z v : Input} {γ : ℝ → Input}

open TorusAtlas
open LatticeAtlas (atom_pack)
open LatticeLift (field_pair)

variable {p δ : ℝ} {Y : ℝ → Helix.Params}

private theorem helix_coeff_zero {i : Site} (hi : i.1 ≠ Helix.ray)
    (x : Helix.Plane) (k : Fin 2) : LatticeAtlas.coefficient (Helix.put x).2 (idx i k) = 0 := by
  by_contra h
  exact hi (Helix.support (0,x,0) (idx i k) h)

/-- Both canonical derivatives vanish off the kick ray. This uses the
solution of the projected metric equations at the actual lifted state. -/
theorem helix_jet_zero {y : Helix.Params} (h : Helix.Prepared u y)
    {i : Site} (hi : i.1 ≠ Helix.ray) :
    magBand (clockJet u (Helix.lift y)) (.inr i) = 0 := by
  have hp (k : Fin 2) : clockJet u (Helix.lift y) (0,0,wave i k) = 0 := by
    have e := h.rate.position.2 (idx i k)
    rw [← field_pair,atom_pack,frame_read,Helix.lift_apply (Helix.rhs u y)] at e
    exact e.symm.trans (helix_coeff_zero hi (Helix.rhs u y).2.1 k)
  have hq (k : Fin 2) : clockJet u (Helix.lift y) (0,wave i k,0) = 0 := by
    have e := h.rate.momentum.2 (idx i k)
    rw [← field_pair,atom_pack,frame_read,Helix.lift_apply (Helix.rhs u y),Atlas.force,neg_mul] at e
    exact neg_eq_zero.mp (e.symm.trans (helix_coeff_zero hi (Helix.rhs u y).2.2 k))
  simp only [magBand,posBand,momBand,basisBand,hp,hq,abs_zero,add_zero]

theorem helix_speed (h : Helix.Clock u p ε Y) (q : Segment u a T ε (Helix.lift ∘ Y)) :
    ∃ V, Speed u T (Helix.lift ∘ Y) V := by
  classical
  apply q.speed_of_finite
  refine ⟨{(Helix.ray,0),(Helix.ray,1)},fun t ht i hi => ?_⟩
  apply helix_jet_zero (h.prepared t (q.in_time ht))
  intro h₁
  apply hi
  obtain ⟨r,k⟩ := i
  change r = Helix.ray at h₁
  subst r
  fin_cases k <;> simp

/-- The clock witness retains its spacetime, curvature, nonzero mode and
strict monotonicity theorems. The observation duration is positive and may
depend on the chosen kick and the chart window. -/
theorem helix_exists (w : Window u a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (p ε T : ℝ) (Y : ℝ → Helix.Params) (V : ℝ),
      |p| < δ ∧ 0 < T ∧ Helix.Clock u p ε Y ∧
      Segment u a T ε (Helix.lift ∘ Y) ∧ Speed u T (Helix.lift ∘ Y) V ∧
      LatticeExact.Vacuum c (u.z ((Helix.lift ∘ Y) 0)) (u.W ((Helix.lift ∘ Y) 0)) := by
  have ha : 0 < a/4 := div_pos w.pos (by norm_num)
  have hb : 0 < ‖Helix.oscillation‖ + 1 := by positivity
  obtain ⟨p,ε,Y,hp,h⟩ := Helix.clock_exists u (lt_min hδ (div_pos ha hb))
  obtain ⟨hp₁,hp₂⟩ := lt_min_iff.mp hp
  have hs : ‖p • Helix.oscillation‖ < a/4 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (abs_nonneg p)).trans_lt ((lt_div_iff₀ hb).mp hp₂)
  have hi : ‖((Helix.lift ∘ Y) 0).2‖ < a/4 := by
    have hk : Helix.lift (Helix.kick s p) = (s,0,p • Helix.oscillation) := by
      rw [Helix.lift_apply]
      simp [Helix.kick,Helix.put_apply]
    rw [Function.comp_apply,h.initial,hk]
    change ‖((0:Coord),p • Helix.oscillation)‖ < a/4
    rw [Prod.norm_def,norm_zero]
    exact max_lt ha hs
  obtain ⟨T,hT,q⟩ := positive_segment h.pos h.full h.regular (fun _ ht => h.time ht) hi
  obtain ⟨V,hV⟩ := helix_speed h q
  exact ⟨p,ε,T,Y,V,hp₁,hT,h,q,hV,Helix.vacuum (h.prepared 0 h.start).ball⟩

#print axioms helix_jet_zero
#print axioms helix_speed
#print axioms helix_exists
end ADM.Quantum.Motion.Moving
