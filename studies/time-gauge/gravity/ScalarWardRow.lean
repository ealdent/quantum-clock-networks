import ScalarWardBase

/-! # Positivity on one active scalar slot under all multiples of a drift -/
noncomputable section
namespace ADM.Quantum.ScalarWard
open JetWard.Regulated TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1650000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]

variable {J : LineNet E} {X : Drift}

/-- Polarize only in the active smearing. No mixed Gram limit is needed. -/
theorem Row.cross (h : Row J X) (p u v : R) :
    Tendsto (fun n => ⟪J n (p * act X u),J n v⟫_ℝ + ⟪J n (p * act X v),J n u⟫_ℝ)
      atTop (𝓝 0) := by
  have hu := ((h p (u+v)).sub (h p u)).sub (h p v)
  simp only [sub_zero] at hu
  apply hu.congr'
  filter_upwards with n
  rw [act_add,mul_add,map_add,map_add,inner_add_left,inner_add_right,inner_add_right]
  ring

/-- For v = k*(δu)², use p = k*δu. Then pδu=v and pδv=(kδv)δu.
The two Ward tests on the right determine the positive diagonal of v. -/
theorem Row.square (h : Row J X) (k u : R) :
    Fades (fun n => J n (k*(act X u)^2)) := by
  let v := k*(act X u)^2
  have he : k * act X u * act X u = v := by unfold v; ring
  have hf : k * act X u * act X v = k * act X v * act X u := by ring
  have hu := (h.cross (k * act X u) u v).sub (h (k * act X v) u)
  simp only [he,hf,add_sub_cancel_right,sub_zero] at hu
  exact Fades.of_sq hu

theorem square_sum (u k : R) (i : Axis) :
    k*(u*cs i)^2 + k*(u * -sn i)^2 = k*u^2 := by
  calc
    _ = k*u^2 * (sn i^2 + cs i^2) := by ring
    _ = _ := by rw [circle,mul_one]

theorem Row.component (h : Row J X) (k : R) (i : Axis) :
    Fades (fun n => J n (k*(X i)^2)) := by
  have hh := (h.square k (sn i)).add (h.square k (cs i))
  simpa only [act_sn,act_cs,← map_add,square_sum] using hh

theorem Row.unit (h : Row J X) (i : Axis) (hi : X i = 1) (f : R) :
    Fades (fun n => J n f) := by
  simpa only [hi,one_pow,mul_one] using h.component f i

theorem Diag₁.vanish (h : Diag₁ J) (f : R) : Fades (fun n => J n f) := by
  have hs : Row J (axis 0) := fun p u => by
    simpa only [act_smul] using h (p • axis 0) u
  exact hs.unit _ (axis_at _) f

#print axioms Row.square
#print axioms Row.component
#print axioms Diag₁.vanish
end ADM.Quantum.ScalarWard
