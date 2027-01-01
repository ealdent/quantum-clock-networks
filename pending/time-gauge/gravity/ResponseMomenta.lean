import ResponsePull

/-! # Exact transformation of both variational momenta under the joint rescaling -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

open Filter
open scoped Topology

def rate (t : ℝ) : J → ℝ
  | none => Real.exp (-t)
  | some _ => Real.exp (4/3*t)

def jac (t : ℝ) : Module.End ℝ (Fields J) where
  toFun v j := rate t j • v j
  map_add' v w := by funext j; exact smul_add _ _ _
  map_smul' s v := by funext j; exact smul_comm (rate t j) s (v j)

theorem jac_proj (t : ℝ) (v : Fields J) :
    jac t (project region.flip v) = project region.flip (jac t v) := by
  funext j
  change rate t j • ((2:ℝ)⁻¹ • (v j + v (region.flip j))) =
    (2:ℝ)⁻¹ • (rate t j • v j + rate t (region.flip j) • v (region.flip j))
  have h : rate t (region.flip j) = rate t j := by cases j <;> rfl
  rw [h,smul_comm,smul_add]

theorem jac_val (t : ℝ) (z : Q) : (path z t).val = jac t z.val := by
  funext j
  cases j <;> rfl

theorem jac_move (t : ℝ) (z : Q) (v : Fields J) :
    (fun r => path (region.move z v r) t) =ᶠ[𝓝 (0:ℝ)]
      (fun r => region.move (path z t) (jac t v) r) := by
  filter_upwards [region.near _ z.property v,
    region.near _ (path z t).property (jac t v)] with r hv hs
  apply Subtype.ext
  rw [jac_val,Region.move,Region.move,dif_pos hv,dif_pos hs]
  simp only [map_add,map_smul,jac_proj,jac_val]

theorem jac_pair (t : ℝ) (p v : Fields J) :
    pairing (jac t p) v = pairing p (jac t v) := by
  rw [pairing_def,pairing_def]
  apply Finset.sum_congr rfl
  intro j _
  change avg ((rate t j • p j) * v j) = avg (p j * (rate t j • v j))
  rw [smul_mul_assoc,mul_smul_comm]

theorem pull_mom (t : ℝ) (z : Q) (a : L) :
    region.mom z (pull t a) = jac t (region.mom (path z t) a) := by
  apply sub_eq_zero.mp
  apply pairing_separates
  intro v
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero,jac_pair]
  apply (region.first_var z (pull t a) v).unique
  apply (region.first_var (path z t) a (jac t v)).congr_of_eventuallyEq
  filter_upwards [jac_move t z v] with r h
  rw [pull_read,h]

theorem jac_pack (t : ℝ) (p : Fields J) :
    unpack (jac t p) =
      (Real.exp (4/3*t) • (unpack p).1, Real.exp (-t) • (unpack p).2) := rfl

#print axioms jac_move
#print axioms jac_pair
#print axioms pull_mom
#print axioms jac_pack

end ADM.Quantum.Response
