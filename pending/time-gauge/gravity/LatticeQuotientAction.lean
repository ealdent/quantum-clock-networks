import LatticeCharacteristic

/-! The compact periodic translation action on the actual TT chart coordinates. -/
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

theorem orbit_zero_entry (u : Point) (x : Coord S) (i : ↥S) :
    orbit u x i 0 = Real.cos (phase i.val.1.val u) * x i 0 -
      Real.sin (phase i.val.1.val u) * x i 1 := by
  rw [orbit, LatticeCharge.rotate_sine, extend_at _ _ i.property, extend_at _ _ i.property]

theorem orbit_one_entry (u : Point) (x : Coord S) (i : ↥S) :
    orbit u x i 1 = Real.sin (phase i.val.1.val u) * x i 0 +
      Real.cos (phase i.val.1.val u) * x i 1 := by
  rw [orbit, LatticeCharge.rotate_cosine, extend_at _ _ i.property, extend_at _ _ i.property]

theorem orbit_add (u : Point) (x y : Coord S) : orbit u (x+y) = orbit u x + orbit u y := by
  funext i b
  fin_cases b <;> simp [orbit_zero_entry,orbit_one_entry] <;> ring

theorem orbit_smul (u : Point) (k : ℝ) (x : Coord S) : orbit u (k • x) = k • orbit u x := by
  funext i b
  fin_cases b <;> simp [orbit_zero_entry,orbit_one_entry] <;> ring

theorem orbit_at_zero (x : Coord S) : orbit 0 x = x := by
  funext i b
  fin_cases b <;> simp [orbit_zero_entry,orbit_one_entry,phase]

theorem orbit_comp (u v : Point) (x : Coord S) :
    orbit u (orbit v x) = orbit (u+v) x := by
  have hp (p : LocalHessian.Lattice) : phase p (u+v) = phase p u + phase p v := by
    simp [phase,mul_add,Finset.sum_add_distrib]
  funext i b
  fin_cases b <;> simp [orbit_zero_entry,orbit_one_entry,hp,Real.cos_add,Real.sin_add] <;> ring

theorem action_at_zero (x : Input S) : action 0 x = x := by
  simp [action,orbit_at_zero]

theorem action_comp (u v : Point) (x : Input S) :
    action u (action v x) = action (u+v) x := by
  simp [action,orbit_comp]

def act (u : Point) : Input S →L[ℝ] Input S :=
  LinearMap.toContinuousLinearMap
    { toFun := action u
      map_add' := by intros; simp [action,orbit_add]
      map_smul' := by intros; simp [action,orbit_smul] }

theorem act_apply (u : Point) (x : Input S) : act u x = action u x := rfl

theorem act_comp (u v : Point) (x : Input S) :
    act u (act v x) = act (u+v) x := action_comp u v x

theorem act_zero (x : Input S) : act 0 x = x := action_at_zero x

theorem act_continuous : Continuous (fun p : Point × Input S => act p.1 p.2) := by
  simp only [act_apply,action]
  refine Continuous.prodMk (by fun_prop) (Continuous.prodMk ?_ ?_) <;>
    refine continuous_pi fun i => continuous_pi fun b => ?_ <;>
    fin_cases b <;> simp only [Fin.zero_eta,Fin.mk_one,orbit_zero_entry,orbit_one_entry,phase] <;>
    fun_prop

theorem act_velocity (u : Point) (j : I) (x : Input S) :
    act u (translationVelocity j x) = translationVelocity j (act u x) := by
  have h := (act u).hasFDerivAt.comp_hasDerivAt 0 (action_axis_hasDerivAt j x)
  apply HasDerivAt.unique _ (action_axis_hasDerivAt j (act u x))
  convert h using 1
  funext r
  change action (r • axis j) (action u x) = action u (action (r • axis j) x)
  rw [action_comp,action_comp,add_comm]

/-- A compact set surjecting onto every translation orbit, stabilizers allowed. -/
def angleBox : Set Point := Icc 0 (fun _ => 2 * Real.pi)

theorem angleBox_compact : IsCompact angleBox := isCompact_Icc

theorem angleBox_nonempty : angleBox.Nonempty :=
  ⟨0,le_rfl,fun _ => Real.two_pi_pos.le⟩

theorem angleBox_rep (u : Point) : ∃ v ∈ angleBox, ∀ x : Input S, act v x = act u x := by
  choose k hk using fun j : I => (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos (u j) 0).exists
  let v : Point := fun j => u j - k j • (2 * Real.pi)
  have hv (j : I) : v j ∈ Icc 0 (2 * Real.pi) := by
    simpa only [v,zero_add] using Ico_subset_Icc_self (hk j)
  have he (p : LocalHessian.Lattice) :
      phase p u = phase p v + ((∑ j, p j * k j : ℤ):ℝ) * (2 * Real.pi) := by
    simp only [phase,v,Int.cast_sum,Int.cast_mul,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [zsmul_eq_mul]
    ring
  have hor (x : Coord S) : orbit v x = orbit u x := by
    funext i b
    fin_cases b <;> simp only [Fin.zero_eta,Fin.mk_one,orbit_zero_entry,orbit_one_entry,he,
      Real.sin_add_int_mul_two_pi,Real.cos_add_int_mul_two_pi]
  exact ⟨v,⟨fun i => (hv i).1,fun i => (hv i).2⟩,fun x => by simp [act_apply,action,hor]⟩

#print axioms angleBox_rep
#print axioms act_velocity
end ADM.Quantum.LatticeChart
