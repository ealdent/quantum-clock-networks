import DeSitterPhysicalIndex
import GowdyPhysicalCriterion

/-! # Spatial translations in the TT basis and on its paired Weyl representation -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

abbrev Space := Physical.Sector
abbrev Op := Product.Op Space

variable (e : Catalog)

/-- The paired Weyl library orders the rotation with a positive upper-right
entry. The negative phase implements pullback of the sine/cosine coefficients. -/
def angles (u : Point) (i : ℕ) := -LocalHessian.phase (e i).1.val u
def shift (u : Point) : Op := Physical.rotate (angles e u)
def mix (u : Point) (i : ℕ) (z : Weyl.Label) := Weyl.Label.rot (angles e u i) z

theorem mix_rule (u : Point) (i : ℕ) (z : Weyl.Label) :
    mix e u i z =
      let a := LocalHessian.phase (e i).1.val u
      (⟨cos a * z.q - sin a * z.r, cos a * z.p - sin a * z.s,
        sin a * z.q + cos a * z.r, sin a * z.p + cos a * z.s⟩ : Weyl.Label) := by
  simp [mix,angles,Weyl.Label.rot,sub_eq_add_neg]

theorem dot_add (p : LatticeTT.Lattice) (x u : Point) :
    LocalHessian.phase p (x+u) = LocalHessian.phase p x + LocalHessian.phase p u := by
  simp [LocalHessian.phase,mul_add,Finset.sum_add_distrib]

def field (i : ℕ) (q r : ℝ) :=
  q • TensorForm.vector (idx (e i) 0) + r • TensorForm.vector (idx (e i) 1)

theorem field_at (i : ℕ) (q r : ℝ) (x : Point) (l j : I) :
    eval x (field e i q r (some (l,j))) =
      LatticeTT.pol (e i).1.val (e i).2 l j *
        (q * sin (LocalHessian.phase (e i).1.val x) + r * cos (LocalHessian.phase (e i).1.val x)) := by
  simp [field,TensorForm.vector,idx,LatticeTT.mode,pack,LatticeTT.tensor,
    TensorForm.shift,LocalHessian.sine_eval,Real.sin_add_pi_div_two,smul_eq_mul]
  ring

theorem translated (i : ℕ) (q r : ℝ) (x u : Point) (j : J) :
    eval (x+u) (field e i q r j) =
      eval x (field e i (cos (LocalHessian.phase (e i).1.val u) * q - sin (LocalHessian.phase (e i).1.val u) * r)
        (sin (LocalHessian.phase (e i).1.val u) * q + cos (LocalHessian.phase (e i).1.val u) * r) j) := by
  rcases j with _|⟨l,j⟩
  · simp [field,TensorForm.vector,LatticeTT.mode,pack]
  rw [field_at,field_at,dot_add,sin_add,cos_add]
  ring

theorem field_mix (i : ℕ) (z : Weyl.Label) (x u : Point) (j : J) :
    eval (x+u) (field e i z.q z.r j) =
      eval x (field e i (mix e u i z).q (mix e u i z).r j) ∧
    eval (x+u) (field e i z.p z.s j) =
      eval x (field e i (mix e u i z).p (mix e u i z).s j) := by
  rw [mix_rule]
  exact ⟨translated e i _ _ x u j,translated e i _ _ x u j⟩

theorem shift_local (u : Point) (i : ℕ) (z : Weyl.Label) (v : Space) :
    shift e u (Physical.Local i z v) = Physical.Local i (mix e u i z) (shift e u v) :=
  Physical.rotate_local _ _ _ _

theorem shift_vacuum (u : Point) : shift e u Physical.vacuumKet = Physical.vacuumKet :=
  Physical.rotate_vacuum _

theorem shift_zero (v : Space) : shift e 0 v = v := by
  have he : angles e 0 = 0 := by ext; simp [angles,LocalHessian.phase]
  rw [shift,he,Physical.rotate_zero]

theorem shift_add (u w : Point) (v : Space) :
    shift e (u+w) v = shift e u (shift e w v) := by
  have he : angles e (u+w) = angles e u + angles e w := by
    ext; simp [angles,dot_add,add_comm]
  rw [shift,he,Physical.rotate_add]
  rfl

theorem shift_continuous (v : Space) : Continuous (fun u => shift e u v) := by
  have h : Continuous (angles e) := by
    apply continuous_pi
    intro i
    unfold angles LocalHessian.phase
    fun_prop
  exact (Physical.rotate_continuous v).comp h

theorem shift_joint : Continuous (fun z : Point × Space => shift e z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact Product.joint_limit (U := fun u : Point × Space => shift e u.1) (V := shift e z.1)
    (x := fun u => u.2) (((shift_continuous e z.2).comp continuous_fst).tendsto z)
    (continuous_snd.tendsto z)

#print axioms mix_rule
#print axioms field_mix
#print axioms shift_local
#print axioms shift_add
#print axioms shift_joint

end ADM.Quantum.HJ.Flow.DeSitter.Torus
