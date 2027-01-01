import DeSitterPhysicalShift

/-! # Descent to a faithful strongly continuous action of the spatial three-torus -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

abbrev Spatial := I → Physical.Circle
def wrap (x : Point) : Spatial := fun i => (x i : Physical.Circle)

theorem wrap_surjective : Function.Surjective wrap := by
  intro t
  have ha (i : I) : ∃ x : ℝ, (x : Physical.Circle) = t i :=
    QuotientAddGroup.mk_surjective (t i)
  choose x hx using ha
  exact ⟨x,funext hx⟩

theorem wrap_quotient : Topology.IsQuotientMap wrap := by
  have ho : IsOpenMap wrap := by
    exact IsOpenMap.piMap (A := fun _ : I => ℝ) (B := fun _ => Physical.Circle)
      (f := fun _ x => (x : Physical.Circle)) (fun _ => QuotientAddGroup.isOpenMap_coe)
      (Eventually.of_forall (fun _ => QuotientAddGroup.mk_surjective))
  exact ho.isQuotientMap (continuous_pi (fun i =>
    (AddCircle.continuous_mk' _).comp (continuous_apply i))) wrap_surjective

variable (e : Catalog)

private theorem angles_integral (x : Point) (hx : wrap x = 0) (i : ℕ) :
    ∃ n : ℤ, angles e x i = (n:ℝ) * (2*π) := by
  have ha (j : I) : ∃ n : ℤ, n • (2*π) = x j :=
    (AddCircle.coe_eq_zero_iff _).mp (congrFun hx j)
  choose n hn using ha
  refine ⟨-∑ j, (e i).1.val j * n j,?_⟩
  unfold angles LocalHessian.phase
  rw [Int.cast_neg,Int.cast_sum,neg_mul,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Int.cast_mul,← hn j,zsmul_eq_mul,mul_assoc]

theorem shift_period (x : Point) (hx : wrap x = 0) (y : Point) :
    shift e (y+x) = shift e y := by
  apply Product.ket_ext
  intro f
  rw [shift,shift,Physical.rotate_ket,Physical.rotate_ket]
  apply congrArg Product.ket
  apply Subtype.ext
  funext i
  have hp : Function.Periodic (fun a => Weyl.R a (f.val i)) (2*π) :=
    fun a => Weyl.R_period a _
  have hadd : angles e (y+x) i = angles e y i + angles e x i := by
    simp [angles,dot_add,add_comm]
  obtain ⟨n,hn⟩ := angles_integral e x hx i
  change Weyl.R (angles e (y+x) i) (f.val i) = Weyl.R (angles e y i) (f.val i)
  rw [hadd,hn]
  exact hp.int_mul n _

theorem shift_factors {x y : Point} (he : wrap x = wrap y) : shift e x = shift e y := by
  have h : wrap (x-y) = 0 := by
    funext i
    change ((x i - y i : ℝ) : Physical.Circle) = 0
    rw [AddCircle.coe_sub]
    exact sub_eq_zero.mpr (congrFun he i)
  simpa only [add_sub_cancel] using shift_period e _ h y

def action (a : Spatial) := shift e (Function.surjInv wrap_surjective a)

theorem action_wrap (u : Point) : action e (wrap u) = shift e u :=
  shift_factors e (Function.surjInv_eq _ _)

theorem action_zero (x : Space) : action e 0 x = x := by
  change action e (wrap 0) x = x
  rw [action_wrap,shift_zero]

theorem action_add (a b : Spatial) (v : Space) :
    action e (a+b) v = action e a (action e b v) := by
  obtain ⟨x,rfl⟩ := wrap_surjective a
  obtain ⟨y,rfl⟩ := wrap_surjective b
  change action e (wrap (x+y)) v = _
  rw [action_wrap,action_wrap,action_wrap,shift_add]

theorem action_continuous (x : Space) : Continuous (fun a => action e a x) := by
  apply wrap_quotient.continuous_iff.mpr
  simpa only [Function.comp_def,action_wrap] using shift_continuous e x

theorem action_joint : Continuous (fun z : Spatial × Space => action e z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact Product.joint_limit (U := fun u : Spatial × Space => action e u.1) (V := action e z.1)
    (x := fun u => u.2) (((action_continuous e z.2).comp continuous_fst).tendsto z)
    (continuous_snd.tendsto z)

def coordinate (j : I) : TensorForm.Ray :=
  ⟨Pi.single j 1,by fin_cases j <;> simp [TensorForm.Forward]⟩

theorem coordinate_phase (j : I) (x : Point) :
    LocalHessian.phase (coordinate j).val x = x j := by
  simp [LocalHessian.phase,coordinate,Pi.single_apply,ite_mul]

def witness (j : I) : Space :=
  Physical.Local (e.symm (coordinate j,0)) ⟨1,0,0,0⟩ Physical.vacuumKet

theorem faithful (a : Spatial) (ha : ∀ j, action e a (witness e j) = witness e j) : a = 0 := by
  obtain ⟨x,rfl⟩ := wrap_surjective a
  funext j
  specialize ha j
  rw [action_wrap,witness,shift_local,shift_vacuum] at ha
  have h := congrArg Weyl.Label.q (Physical.local_injective _ ha)
  have hc : Real.cos (x j) = 1 := by simpa [mix_rule,coordinate_phase] using h
  obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff _).mp hc
  exact (AddCircle.coe_eq_zero_iff _).mpr ⟨n,by rw [zsmul_eq_mul,hn]⟩

theorem action_injective : Function.Injective (action e) := by
  intro a b hab
  apply sub_eq_zero.mp
  apply faithful e
  intro j
  rw [sub_eq_neg_add,action_add,hab,← action_add,neg_add_cancel,action_zero]

theorem shifts_eq_iff (x y : Point) : shift e x = shift e y ↔ wrap x = wrap y := by
  rw [← action_wrap,← action_wrap,(action_injective e).eq_iff]

#print axioms wrap_quotient
#print axioms action_add
#print axioms action_joint
#print axioms faithful
#print axioms shifts_eq_iff

end ADM.Quantum.HJ.Flow.DeSitter.Torus
