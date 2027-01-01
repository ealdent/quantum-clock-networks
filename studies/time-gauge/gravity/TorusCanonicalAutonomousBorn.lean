import TorusCanonicalAutonomousRead
/-! # A normalized physical record law determined by the zero sector -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

variable {ι κ : Type} {A : ι → Type} [Fintype ι] [∀ i, Fintype (A i)]
open ContinuousLinearMap (adjoint)

variable [Fintype κ] {m : Program A κ} {V : Pathway A}

theorem Solves.extract (H : Solves m V) (i : ι) (x : System) :
    Autonomous.extract m i (encode m V x) = V i x := by
  rw [extract_at,sector_fix m (H.ground _),encode_at,smul_smul,inv_mul_cancel₀ (factor_ne i),one_smul]

theorem Solves.born (H : Solves m V) (i : ι) (o : A i) (x : System) :
    (⟪encode m V x,effect m i o (encode m V x)⟫_ℂ).re = ‖V i x o‖^2 := by
  rw [effect_born,amplitude_at,H.extract]

theorem Solves.inner (H : Solves m V) (i : ι) (x y : Book A) :
    ⟪Autonomous.extract m i x,Autonomous.extract m i y⟫_ℂ = ⟪x,sector m y⟫_ℂ := by
  have hproj (z : Book A) : Autonomous.extract m i (sector m z) = Autonomous.extract m i z := by
    rw [extract_at,sector_fix m (sector_zero ..),extract_at]
  have hpair : ⟪sector m x,sector m y⟫_ℂ = ⟪x,sector m y⟫_ℂ := by
    refine ((sector_projection m).isSelfAdjoint.isSymmetric x (sector m y)).trans ?_
    exact congrArg (fun z => ⟪x,z⟫_ℂ) (sector_fix m (sector_zero ..))
  rw [← hproj x,← hproj y,← hpair]
  obtain ⟨x',hx⟩ := (H.kernel _).mp (sector_zero m x)
  obtain ⟨y',hy⟩ := (H.kernel _).mp (sector_zero m y)
  rw [← hx,← hy,H.extract,H.extract,LinearIsometry.inner_map_map,LinearIsometry.inner_map_map]

/-- Identity on the whole physical space, zero on its orthogonal complement. -/
theorem Solves.total (H : Solves m V) (i : ι) : ∑ o, effect m i o = sector m := by
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.sum_apply,inner_sum,← H.inner i,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [effect,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    amplitude_at,amplitude_at]

theorem Solves.normalized (H : Solves m V) (i : ι) {z : Book A}
    (hz : constraint m z = 0) :
    (∑ o, effect m i o) z = z := by rw [H.total,sector_fix m hz]

#print axioms Solves.extract
#print axioms Solves.born
#print axioms Solves.inner
#print axioms Solves.total
#print axioms Solves.normalized

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
