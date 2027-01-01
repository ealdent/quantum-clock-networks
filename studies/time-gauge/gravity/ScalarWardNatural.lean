import ScalarWardLeading

/-! # Forward propagation of the mixed Ward defect -/
noncomputable section
namespace ADM.Quantum.ScalarWard.Four
open JetWard JetWard.Regulated TorusSpace Filter Electric
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 2200000


def residue (j : ℕ) (X : Drift) (f : R) (x : V) :=
  D X (rise j f x) - rise j f (D X x) - rise j (act X f) x

variable {x : V} {j : ℕ}

theorem blend_sub (x y : V) : blend (x-y) = blend x - blend y := by
  simp only [blend,upper,lower,map_sub,Prod.fst_sub,Prod.snd_sub]
  abel

theorem blend_mk (a b : ℝ) (p : Body) : blend (mk a p 0 b) = p := by
  rw [blend,upper_mk,lower_mk,add_zero]

theorem blend_D (X : Drift) (h : lower x = 0) : blend (D X x) = vec X (blend x) := by
  simp [D_apply,blend,h]

theorem blend_clean (h : lower x = 0) : blend x = upper x := by
  rw [blend,h,add_zero]

theorem vec_apply (X : Drift) (p : Body) :
    vec X p = (zeroLie X p.1,oneLie X p.2.1,twoLie X p.2.2) := rfl

theorem hidden (X : Drift) (f : R) (h : Low j x) (hj : j < 3)
    (hc : lower x = 0) : blend (residue j X f x) = 0 := by
  rw [residue,blend_sub,blend_sub,blend_D X (h.clean (by omega) f)]
  interval_cases j
  · rw [edge0 f h,edge0 f (h.action X),edge0 _ h]
    simp only [blend_mk,vec_apply,map_zero,show bottom (D X x) = 0 from rfl,zero_smul,
      map_smul,show zeroLie X f = act X f from rfl]
    change _ - (0 : Body) - _ = _
    rw [sub_zero,sub_self]
  · rw [edge1 f h,edge1 f (h.action X),edge1 _ h,blend_D X hc]
    simp only [blend_mk,vec_apply,map_zero,sub_eq_zero]
    change (0,cov X ((blend x).1 • grad f),0) - (0,act X (blend x).1 • grad f,0) =
      ((0, (blend x).1 • grad (act X f),0) : Body)
    rw [cov_mul,cov_grad]
    simp
  · rw [edge2 f h,edge2 f (h.action X),edge2 _ h,blend_D X hc]
    simp only [blend_mk,vec_apply,map_zero,sub_eq_zero,cross_apply]
    change (0,0,chart.drag X (Electric.cross (grad f) (blend x).2.1)) -
      (0,0,Electric.cross (grad f) (cov X (blend x).2.1)) =
      ((0,0,Electric.cross (grad (act X f)) (blend x).2.1) : Body)
    rw [cross_lie,cov_grad]
    simp

theorem final_residue (X : Drift) (f : R) (h : Low 3 x)
    (hc : lower x = 0) : residue 3 X f x = 0 := by
  rw [residue,edge3 f h,edge3 f (h.action X),edge3 _ h,blend_D X hc,vec_apply]
  apply parts.injective
  simp [top,D_apply,dot_apply]
  change -avg (dot (grad f) (chart.drag X (blend x).2.2)) - avg (dot (grad (act X f)) (blend x).2.2) = 0
  linarith only [wedge_row X f (blend x).2.2]

theorem next_residue (X : Drift) (f g : R) (h : Low j x) (hj : j < 3)
    (hc : lower x = 0) : rise (j+1) g (residue j X f x) = 0 := by
  have he := hidden X f h hj hc
  have hl : Low (j+1) (residue j X f x) :=
    (((h.next (by omega) f).action X).sub ((h.action X).next (by omega) f)).sub
      (h.next (by omega) _)
  interval_cases j
  · rw [edge1 g hl,he]
    apply parts.injective
    simp
  · rw [edge2 g hl,he]
    apply parts.injective
    simp
  · rw [edge3 g hl,he]
    apply parts.injective
    simp [top]

#print axioms final_residue
#print axioms next_residue
end ADM.Quantum.ScalarWard.Four
