import GowdyDefectBackreaction

/-! # A prescribed, minimum-energy escape of angular momentum in exact vacuum gravity -/
noncomputable section
namespace ADM.Gowdy.Defect
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 215000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 1250000
set_option maxRecDepth 2300


variable (A : ℝ)

theorem no_C1 (ha : A ≠ 0) :
    ¬ Tendsto (fun n => dx (metric (phi A n) (gamma A n) 3 3) (1,0)) atTop
      (𝓝 (dx (metric (low A).q (effective A) 3 3) (1,0))) := by
  have h₁ : ∀ n, dx (metric (phi A n) (gamma A n) 3 3) (1,0) = 2*A := by
    intro n
    change dx (fiberZ (phi A n)) (1,0) = 2*A
    have he : phi A n (1,0) = 0 := by simp [phi,Pair.q,Mode.shape,low,high]
    rw [(show dx (fiberZ (phi A n)) (1,0) = _ from
      (fiberZ_x (smooth_phi A n).regular (1,0) zero_lt_one).deriv),Cx,initial_dx,fiberZ,he,
      Real.exp_zero]
    ring
  have h₂ : dx (metric (low A).q (effective A) 3 3) (1,0) = A := by
    change dx (fiberZ (low A).q) (1,0) = A
    have he : (low A).q (1,0) = 0 := by simp [Pair.q,Mode.shape,low]
    rw [(show dx (fiberZ (low A).q) (1,0) = _ from
      (fiberZ_x (low A).regular (1,0) zero_lt_one).deriv),Cx,(low_initial A 0).2,
      Real.cos_zero,fiberZ,he,Real.exp_zero]
    ring
  simp only [h₁,h₂]
  intro h
  have he : 2*A = A := tendsto_nhds_unique tendsto_const_nhds h
  exact ha (by linarith)

/-- One explicit assignment at every prescribed nonzero charge per radian. -/
theorem prescribed {q : ℝ} (hq : 0 < q) :
    ∃ A : ℝ, 0 < A ∧ J A = q ∧
      (∀ n, Vacuum (phi A n) (gamma A n) ∧ Toroidal (phi A n) (gamma A n) ∧
        CurvedSlices (phi A n) (gamma A n) ∧
        (∀ t : ℝ, 0 < t → charge (low A).q t = 2*Real.pi*q ∧
          charge (high A n).q t = -(2*Real.pi*q) ∧ charge (phi A n) t = 0) ∧
        total (energy (high A n).q) 1 0 = 2*Real.pi*q ∧
        total (energy (phi A n)) 1 0 = 2*Real.pi*(2*q) ∧
        (∀ f : Field, Regular f → charge f 1 = -(2*Real.pi*q) →
          2*Real.pi*q ≤ total (energy f) 1 0)) ∧
      Toroidal (low A).q (effective A) ∧ ¬ Vacuum (low A).q (effective A) ∧
      (∀ i j, TendstoLocallyUniformlyOn (fun n => metric (phi A n) (gamma A n) i j)
        (metric (low A).q (effective A) i j) atTop halfPlane ∧
        TendstoLocallyUniformlyOn (fun n => inverse (phi A n) (gamma A n) i j)
        (inverse (low A).q (effective A) i j) atTop halfPlane ∧
        Weak (fun n => source A n i j) (einstein (low A).q (effective A) i j) ∧
        (∀ p : Point, 0 < p.1 → einstein (low A).q (effective A) i j p =
          q/(2*p.1)*beam i*beam j)) := by
  let a := Real.sqrt (2*q)
  have ha : 0 < a := by unfold a; positivity
  have hs : a^2 = 2*q := Real.sq_sqrt (by positivity)
  have hj : J a = q := by rw [J,hs]; ring
  refine ⟨a,ha,hj,?_,effective_torus a,not_vacuum a ha.ne',?_⟩
  · intro n
    refine ⟨vacuum a n,toroidal a n,curved a n ha.ne',?_,?_,?_,?_⟩
    · intro t ht
      rw [low_charge a ht,high_charge a n ht,neutral a n ht,hj]
      exact ⟨rfl,rfl,rfl⟩
    · rw [initial_high_energy,hj]
    · rw [initial_energy,hs]
    intro f hf h
    have hm := minimal hf zero_lt_one
    rwa [h,abs_neg,abs_of_nonneg (by positivity)] at hm
  intro i j
  refine ⟨metric_uniform a i j,inverse_uniform a i j,backreaction a i j,?_⟩
  intro p hp
  rw [effective_einstein a p hp,hs]
  ring

theorem spacetime_source (i j : Four) {w : Field} (hw : Smooth1 w)
    (a b : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun n => ∫ u in s..t, ∫ x in a..b, w (u,x) * source A n i j (u,x)) atTop
      (𝓝 (∫ u in s..t, ∫ x in a..b, w (u,x) * (A^2/(4*u)*beam i*beam j))) := by
  exact ((backreaction A i j).congr (F:=fun n => source A n i j)
    (G:=fun p => A^2/(4*p.1)*beam i*beam j)
    (fun _ _ _ => rfl) (fun p hp => effective_einstein A p hp i j)).spacetime hw a b hs ht

#print axioms no_C1
#print axioms prescribed
#print axioms spacetime_source

end ADM.Gowdy.Defect
