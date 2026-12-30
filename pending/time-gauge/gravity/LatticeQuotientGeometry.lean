import LatticeQuotientUnique

/-! The same translation matches the nonlinear spatial metric and the
physical momentum including the subtracted volume covector restored. -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Filter Set
open LocalHessian (phase)
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

variable {S : Finset Site} {s c : ℝ}

theorem moment_action (a : Point) (x : Input S) : moment (action a x) = moment x := by
  funext j
  rw [moment_coord_sum,moment_coord_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg ((i.val.1.val j : ℝ) * ·)
  simp only [action, orbit_zero_entry, orbit_one_entry]
  let θ := phase i.val.1.val a
  calc
    _ = (Real.sin θ ^ 2 + Real.cos θ ^ 2) *
        (x.2.1 i 0 * x.2.2 i 1 - x.2.1 i 1 * x.2.2 i 0) := by unfold θ; ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,one_mul]

theorem translated_volumeCovector {z w : Q} {a : Point} (hq : (g z).q = shifted a (g w).q) :
    (volumeCovector z 1).1 = shifted a (volumeCovector w 1).1 := by
  have hd : det (g z).q = translate a (det (g w).q) := by
    rw [hq]
    rfl
  have hv : (g z).v = translate a (g w).v := by
    apply eval_ext
    intro p
    change Real.sqrt (eval p (det (g z).q)) = Real.sqrt (eval (p+a) (det (g w).q))
    rw [hd,eval_translate]
  have hw : (g z).w = translate a (g w).w := by
    apply eval_ext
    intro p
    change (eval p (g z).v)⁻¹ = (eval (p+a) (g w).v)⁻¹
    rw [hv,eval_translate]
  have hb : (g z).b = shifted a (g w).b := by
    change invMetric (g z).q (g z).w = shifted a (invMetric (g w).q (g w).w)
    rw [hq,hw]
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  simp only [volumeCovector,one_mul,hb,hv]
  rfl

variable (u : Chart S s c) {x y : Input S}

theorem Chart.translated_metric (a : Point) (hx : Inside s u.t x)
    (hy : Inside s u.t (action a x)) : u.q (action a x) = shifted a (u.q x) := by
  rw [u.physical_metric hy, u.physical_metric hx, shifted_scale, shifted_add,
    shifted_delta, ← field_orbit]
  rfl

theorem Chart.translated_momentum (a : Point) (hx : Inside s u.t x)
    (hy : Inside s u.t (action a x)) : (u.W (action a x)).P = shifted a (u.W x).P := by
  have hv := translated_volumeCovector (z:=u.z (action a x)) (w:=u.z x)
    (u.translated_metric a hx hy)
  change c • (volumeCovector (u.z (action a x)) 1).1 + u.P (action a x) =
    shifted a (c • (volumeCovector (u.z x) 1).1 + u.P x)
  rw [hv,u.orbit_P a hx hy,shifted_add,shifted_scale]

theorem Chart.same_orbit_data (hx : Inside s u.t x) (hy : Inside s u.t y)
    (hm : SameOrbit x y) :
    ∃ a, x = action a y ∧ u.q x = shifted a (u.q y) ∧
      (u.W x).P = shifted a (u.W y).P ∧ u.H x = u.H y ∧ moment x = moment y := by
  obtain ⟨a,rfl⟩ := hm
  exact ⟨a,rfl,u.translated_metric a hy hx,u.translated_momentum a hy hx,
    u.invariant_on a hy hx,moment_action a y⟩

#print axioms Chart.same_orbit_data
end ADM.Quantum.LatticeChart
