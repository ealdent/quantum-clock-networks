import JetWardLimitContact

/-!
# The scalar lapse on the three-torus

All Ward tests concern a single real diagonal at a time. The output
maps can have unbounded norms, and the spaces can vary at every step.
-/
noncomputable section
namespace ADM.Quantum.ScalarWard
open JetWard.Regulated TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1550000

abbrev Axis := Fin 3
abbrev Drift := Axis → R

/-- Spatial transport of an ordinary scalar, with no divergence term. -/
def act (X : Drift) (f : R) : R := ∑ i, X i * chart.d i f

theorem act_add (X : Drift) (u v : R) :
    act X (u+v) = act X u + act X v := by
  simp only [act,map_add,mul_add,Finset.sum_add_distrib]

theorem act_smul (X : Drift) (p : R) (u : R) :
    act (p • X) u = p * act X u := by
  simp only [act,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem act_sn (X : Drift) (i : Axis) : act X (sn i) = X i * cs i := by
  simp [act,d_sn,mul_ite]

theorem act_cs (X : Drift) (i : Axis) : act X (cs i) = X i * -sn i := by
  simp [act,d_cs,mul_ite]

def axis (i : Axis) : Drift := Pi.single i 1
theorem axis_at (i : Axis) : axis i i = 1 := Pi.single_eq_same _ _
theorem axis_off {i j : Axis} (h : i ≠ j) : axis i j = 0 := Pi.single_eq_of_ne h.symm _

def plane (i j : Axis) (g : R) : Drift :=
  Pi.single j (chart.d i g) - Pi.single i (chart.d j g)

theorem plane_at {i j : Axis} (h : i ≠ j) (g : R) :
    plane i j g j = chart.d i g := by
  rw [plane,Pi.sub_apply,Pi.single_eq_same,Pi.single_eq_of_ne h.symm,sub_zero]

theorem plane_off {i j k : Axis} (hi : k ≠ i) (hj : k ≠ j) (g : R) :
    plane i j g k = 0 := by
  rw [plane,Pi.sub_apply,Pi.single_eq_of_ne hj,Pi.single_eq_of_ne hi,sub_zero]

theorem plane_kill (i j : Axis) (g : R) : act (plane i j g) g = 0 := by
  simp only [act,plane,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,Pi.single_apply,ite_mul,
    zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

variable (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]

abbrev LineNet := (n : ℕ) → R →ₗ[ℝ] E n
abbrev PairNet := (n : ℕ) → R →ₗ[ℝ] R →ₗ[ℝ] E n
abbrev TripleNet := (n : ℕ) → R →ₗ[ℝ] R →ₗ[ℝ] R →ₗ[ℝ] E n

variable {E}

/-- A single active slot, with all spectators fixed by this direction. -/
def Row (J : LineNet E) (X : Drift) :=
  ∀ p u : R, Tendsto (fun n => ⟪J n (p * act X u), J n u⟫_ℝ) atTop (𝓝 0)

def Diag₁ (J : LineNet E) :=
  ∀ (X : Drift) (u : R), Tendsto (fun n => ⟪J n (act X u), J n u⟫_ℝ) atTop (𝓝 0)

def Diag₂ (T : PairNet E) (X : Drift) :=
  ∀ u v : R, Tendsto (fun n =>
    ⟪T n (act X u) v + T n u (act X v), T n u v⟫_ℝ) atTop (𝓝 0)

def Diag₃ (T : TripleNet E) :=
  ∀ (X : Drift) (u v w : R), Tendsto (fun n =>
    ⟪T n (act X u) v w + T n u (act X v) w + T n u v (act X w), T n u v w⟫_ℝ)
    atTop (𝓝 0)

#print axioms plane_kill
#print axioms act_smul
end ADM.Quantum.ScalarWard
