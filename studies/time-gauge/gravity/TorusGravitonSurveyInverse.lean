import TorusGravitonSurveyInverseRadius

/-! # Global calibration of vacuum profiles with an unknown carrier phase -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open Filter Set
open scoped Classical Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {p q : Scene}

theorem identify_lag (hp : ‖p.2‖ = 1) (hx : p.1.2.1 ≠ 0)
    (he : ∀ j, diskInput p j = diskInput q j) : lag p.1 = lag q.1 := by
  have h (j : Tag) (hj : multiple j = 1) :
      turn (offset j * lag p.1) = turn (offset j * lag q.1) := by
    have hj' := he j
    rw [diskInput_step p hj,diskInput_step q hj,← he 0] at hj'
    exact mul_left_cancel₀ (diskInput_ne hp hx) hj'
  apply turn_injective_pair _ (h 3 rfl)
  have h₁ := h 1 rfl
  rwa [show offset 1 = 1 by rfl,one_mul,one_mul] at h₁

/-- All three parameters and the carrier are fixed away from both
exceptional sets. Nondegeneracy is required only of the first scene. -/
theorem identify_regular (hk : p.1.1 ≠ 0) (hp : ‖p.2‖ = 1) (hq : ‖q.2‖ = 1)
    (hx : p.1.2.1 ≠ 0) (ht : p.1.2.1 ≠ p.1.2.2) (he : signature p = signature q) :
    p = q := by
  have hf := identify_final hk hp hq hx ht he
  have hi := identify_inputs hp hq hf he
  obtain ⟨hs,hz⟩ := identify_start hp hx hi
  have hl := identify_lag hp hx hi
  unfold lag Edge.angle at hl
  rw [← hs,← hf] at hl
  have hd : Real.exp (-p.1.2.1) - Real.exp (-p.1.2.2) ≠ 0 :=
    sub_ne_zero.mpr fun h => ht (neg_injective (Real.exp_injective h))
  exact Prod.ext (Prod.ext (mul_right_cancel₀ hd hl) (Prod.ext hs hf)) hz

private theorem zero_start (hp : p.1.2.1 = 0) (j : Tag) :
    signature p j = -(Real.tanh p.1.2.2:ℂ) := by
  simp [signature,profile,hp,Real.tanh_zero,mob]

/-- At launch a free carrier can obscure the zero signal. Equality of
the first and doubled carrier already forces the launch value to zero. -/
private theorem launch_flat (hp : ‖p.2‖ = 1) (ht : p.1.2.1 = p.1.2.2)
    (he : signature p 0 = signature p 5) : signature p 0 = 0 := by
  have hi := mob_injective (abs_tanh p.1.2.2) (diskInput_lt hp 0) (diskInput_lt hp 5) he
  rw [diskInput_five,diskInput_zero] at hi
  have ha : (Real.tanh p.1.2.1:ℂ)*p.2 = (Real.tanh p.1.2.1:ℂ) :=
    mul_right_cancel₀ (norm_ne_zero_iff.mp (hp.trans_ne one_ne_zero)) hi.symm
  change mob (Real.tanh p.1.2.2) (diskInput p 0) = 0
  rw [diskInput_zero,ha,ht,mob,sub_self,zero_div]

private theorem mixed_start (hp : p.1.2.1 = 0) (hq : ‖q.2‖ = 1)
    (ht : q.1.2.1 = q.1.2.2) (he : signature p = signature q) :
    p.1.2.1 = p.1.2.2 := by
  have h := launch_flat hq ht (by rw [← he,zero_start hp,zero_start hp])
  rw [← he,zero_start hp,neg_eq_zero,Complex.ofReal_eq_zero] at h
  exact hp.trans (tanh_injective (Real.tanh_zero.trans h.symm))

theorem inverse {p q : Scene} (hp : p.1.1 ≠ 0) (hq : q.1.1 ≠ 0)
    (hp' : ‖p.2‖ = 1) (hq' : ‖q.2‖ = 1) (he : signature p = signature q) :
    p.1 = q.1 ∨ (p.1.2.1 = p.1.2.2 ∧ q.1.2.1 = q.1.2.2) ∨
      (p.1.2.1 = 0 ∧ q.1.2.1 = 0 ∧ p.1.2.2 = q.1.2.2) := by
  by_cases h : p.1.2.1 ≠ 0 ∧ p.1.2.1 ≠ p.1.2.2
  · exact .inl (congrArg Prod.fst (identify_regular hp hp' hq' h.1 h.2 he))
  by_cases h' : q.1.2.1 ≠ 0 ∧ q.1.2.1 ≠ q.1.2.2
  · exact .inl (congrArg Prod.fst (identify_regular hq hq' hp' h'.1 h'.2 he.symm).symm)
  right
  by_cases hx : p.1.2.1 = 0
  · by_cases hy : q.1.2.1 = 0
    · have h₀ := congrFun he 0
      rw [zero_start hx,zero_start hy] at h₀
      exact .inr ⟨hx,hy,tanh_injective (Complex.ofReal_inj.mp (neg_injective h₀))⟩
    have hu := not_ne_iff.mp (fun hh => h' ⟨hy,hh⟩)
    exact .inl ⟨mixed_start hx hq' hu he,hu⟩
  have ht := not_ne_iff.mp (fun hh => h ⟨hx,hh⟩)
  by_cases hy : q.1.2.1 = 0
  · exact .inl ⟨ht,mixed_start hy hp' ht he.symm⟩
  exact .inl ⟨ht,not_ne_iff.mp (fun hh => h' ⟨hy,hh⟩)⟩

private theorem scene_launch (n : ℕ) {u : Edge.Parameters} (hu : u.2.1 = u.2.2)
    (j : Tag) : signature (scene n u) j = 0 := by
  have hl : lag u = 0 := by simp [lag,Edge.angle,hu]
  simp [signature,scene,profile,mob,hl,turn_zero,hu]

/-- At a common carrier index the physical scene realizes exactly the
two exceptional fibres allowed by the blind inverse. -/
theorem scene_signature_iff (n : ℕ) {u v : Edge.Parameters}
    (hu : u.1 ≠ 0) (hv : v.1 ≠ 0) :
    signature (scene n u) = signature (scene n v) ↔
      u = v ∨ (u.2.1 = u.2.2 ∧ v.2.1 = v.2.2) ∨
        (u.2.1 = 0 ∧ v.2.1 = 0 ∧ u.2.2 = v.2.2) := by
  constructor
  · exact inverse (p:=scene n u) (q:=scene n v) hu hv (turn_unit _) (turn_unit _)
  rintro (rfl|⟨h,h'⟩|⟨h,h',ht⟩)
  · rfl
  · exact funext fun j => (scene_launch n h j).trans (scene_launch n h' j).symm
  · funext j
    rw [zero_start (p:=scene n u) h,zero_start (p:=scene n v) h']
    exact congrArg (fun t => -(Real.tanh t:ℂ)) ht

#print axioms identify_regular
#print axioms inverse
#print axioms scene_signature_iff

end ADM.Quantum.Osgood.Pair.Survey
