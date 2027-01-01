import ScalarWardRow

/-! # Scalar pairs in dimension at least two, by spectator perturbation -/
noncomputable section
namespace ADM.Quantum.ScalarWard
open JetWard.Regulated TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1650000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]

variable {T : PairNet E} {X : Drift}

theorem shift_square (k x y : R) :
    let t := (1/2:ℝ) • k
    t*(x+y)^2 + t*(x-y)^2 - t*x^2 - t*x^2 = k*y^2 := by
  apply eval_ext
  intro w
  simp only [map_sub,map_add,map_mul,map_pow,map_smul,smul_eq_mul]
  ring

/-- Polarize a moving annihilator. Terms with spectator u already fade.
The coefficient D may depend on any further spectators held fixed. -/
theorem replace_square (D : R → R) (ha : ∀ f g, D (f+g) = D f+D g)
    (hs : ∀ f g, Fades (fun n => T n g (f*(D g)^2)))
    (u : R) (hu : ∀ v, Fades (fun n => T n u v)) (g k : R) :
    Fades (fun n => T n g (k*(D u)^2)) := by
  have hsub (x y : R) : D (x-y) = D x - D y := by
    rw [eq_sub_iff_add_eq,← ha,sub_add_cancel]
  let t : R := (1/2:ℝ) • k
  have hi : Fades (fun n => T n g (t*(D g+D u)^2)) := by
    have hh := (hs t (g+u)).sub (hu (t*(D (g+u))^2))
    simp only [ha,map_add,LinearMap.add_apply] at hh
    convert hh using 1
    funext n
    exact (add_sub_cancel_right _ _).symm
  have hj : Fades (fun n => T n g (t*(D g-D u)^2)) := by
    have hh := (hs t (g-u)).add (hu (t*(D (g-u))^2))
    simp only [hsub,map_sub,LinearMap.sub_apply] at hh
    convert hh using 1
    funext n
    exact (sub_add_cancel _ _).symm
  have hz := (((hi.add hj).sub (hs t g))).sub (hs t g)
  simpa only [← map_add,← map_sub,t,shift_square] using hz

theorem Diag₂.row (h : ∀ p : R, Diag₂ T (p • X)) (g : R) (hg : act X g = 0) :
    Row (fun n => T n g) X := by
  intro p u
  simpa only [act_smul,hg,mul_zero,map_zero,LinearMap.zero_apply,zero_add] using h p g u

def OnPlane (i j : Axis) (T : PairNet E) : Prop :=
  ∀ X : Drift, (∀ k, k ≠ i → k ≠ j → X k = 0) → Diag₂ T X

namespace OnPlane
variable {i j : Axis} (h : OnPlane i j T)
include h

theorem fixed (g : R) (hg : chart.d j g = 0) (k : R) :
    Fades (fun n => T n g k) := by
  have he : act (axis j) g = 0 := by
    simp only [act,axis,Pi.single_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,if_true,hg]
  have hw : ∀ p : R, Diag₂ T (p • axis j) :=
    fun p => h _ fun l _ hj => by simp only [Pi.smul_apply,axis_off hj.symm,smul_zero]
  exact (Diag₂.row hw g he).unit j (axis_at j) k

theorem square (hne : i ≠ j) (f g : R) :
    Fades (fun n => T n g (f*(chart.d i g)^2)) := by
  have hw : ∀ p : R, Diag₂ T (p • plane i j g) :=
    fun p => h _ fun l hi hj => by simp only [Pi.smul_apply,plane_off hi hj,smul_zero]
  simpa only [plane_at hne] using (Diag₂.row hw g (plane_kill i j g)).component f j

theorem vanish (hne : i ≠ j) (g f : R) : Fades (fun n => T n g f) := by
  have hs : chart.d j (sn i) = 0 := by rw [d_sn,if_neg hne.symm]
  have hc : chart.d j (cs i) = 0 := by rw [d_cs,if_neg hne.symm]
  have hp := replace_square (chart.d i) (map_add _) (h.square hne)
  have hh := (hp _ (h.fixed _ hs) g f).add (hp _ (h.fixed _ hc) g f)
  have he : f * (cs i)^2 + f * (-sn i)^2 = f := by
    simpa only [one_mul,one_pow,mul_one] using square_sum 1 f i
  simpa only [d_sn,d_cs,if_true,← map_add,he] using hh

end OnPlane

theorem pair (h : ∀ X, Diag₂ T X) (u v : R) : Fades (fun n => T n u v) :=
  OnPlane.vanish (T:=T) (i:=0) (j:=1) (fun X _ => h X) (by decide) u v

#print axioms replace_square
#print axioms OnPlane.vanish
#print axioms pair
end ADM.Quantum.ScalarWard
