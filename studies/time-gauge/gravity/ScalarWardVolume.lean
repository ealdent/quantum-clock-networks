import ScalarWardTests

/-! # A nonzero local alternating four-form from actual normal products -/
noncomputable section
namespace ADM.Quantum.ScalarWard.Four
open JetWard JetWard.Regulated TorusSpace Filter Electric
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 2200000


def vol (f g h l : R) : ℝ :=
  avg (dot (grad f) (Electric.cross (grad g) (l • grad h)))

theorem chief_four (f g h l : R) : chief [f,g,h,l] = top (vol f g h l) := by
  have h₀ : Low 0 (chief []) := low_vac
  have h₁ : Low 1 (chief [l]) := level [l] (by simp)
  have h₂ : Low 2 (chief [h,l]) := level [h,l] (by simp)
  have h₃ : Low 3 (chief [g,h,l]) := level [g,h,l] (by simp)
  change rise 3 f (chief [g,h,l]) = _
  rw [edge3 _ h₃]
  change top (avg (dotMap (grad f) (blend (rise 2 g (chief [h,l]))).2.2)) = _
  rw [edge2 _ h₂,blend_mk]
  change top (avg (dotMap (grad f) (crossMap (grad g)
    (blend (rise 1 h (chief [l]))).2.1))) = _
  rw [edge1 _ h₁,blend_mk]
  change top (avg (dotMap (grad f) (crossMap (grad g)
    ((blend (rise 0 l (chief []))).1 • grad h)))) = _
  rw [edge0 _ h₀,blend_mk]
  change top (avg (dotMap (grad f) (crossMap (grad g) (((1:ℝ) • l) • grad h)))) = _
  rw [one_smul]
  rfl

theorem swap (f g h l : R) : vol g f h l = - vol f g h l := by
  rw [vol,vol,← map_neg]
  congr 1
  simp [dot,Electric.cross]
  ring

theorem positive : 0 < vol (sn 0) (sn 1) (sn 2) (cs 0*cs 1*cs 2) := by
  let k := cs 0*cs 1*cs 2
  have he : vol (sn 0) (sn 1) (sn 2) k = avg (k*k) := by
    rw [vol]
    congr 1
    simp [dot,Electric.cross,grad_at,d_sn,k]
    ring
  rw [he]
  apply lt_of_le_of_ne (avg_nonneg k)
  intro h
  have hz := congrArg (eval 0) (avg_square k h.symm)
  simp [k] at hz

theorem last_limit (f g h l : R) :
    Strong (fun n => (A n).word [f,g,h,l]) (top (vol f g h l)) := by
  rw [← chief_four]
  exact Follows.full (follows [f,g,h,l] (by simp))

theorem comm_limit (f g h l : R) :
    Strong (fun n => (A n).bracket f g ((A n).word [h,l])) (top (2 * vol f g h l)) := by
  have e : top (2 * vol f g h l) = top (vol f g h l) - top (vol g f h l) := by
    apply parts.injective
    simp [top,swap f g h l,two_mul]
  rw [e]
  exact (last_limit f g h l).sub (last_limit g f h l)

theorem response :
    ∃ f g h l : R, ∃ r : ℝ, 0 < r ∧
      Tendsto (fun n => ‖(A n).bracket f g ((A n).word [h,l])‖) atTop (𝓝 r) := by
  refine ⟨sn 0,sn 1,sn 2,cs 0*cs 1*cs 2,_,?_,(comm_limit _ _ _ _).limit.norm⟩
  rw [top_norm]
  exact abs_pos.mpr (mul_pos (by norm_num) positive).ne'

#print axioms chief_four
#print axioms response
end ADM.Quantum.ScalarWard.Four
