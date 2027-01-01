import LatticeExactContract
import LatticeChartComplete
import LatticeChartProduct

/-! # Small nonlinear equations in the real weighted Fourier algebra -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter LocalHessian
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cost_separate {f : (Family E)} (h : ∀ ε : ℝ, 0 < ε → Cost f ε) : f = 0 := by
  funext s
  apply eval_ext
  intro x
  simp only [Pi.zero_apply,map_zero]
  by_contra hne
  have hp := abs_pos.mpr hne
  linarith [(h _ (half_pos hp)).eval s x]

theorem solve_small (F : (Family E) → (Family E)) {M : ℝ} (hm : 0 < M)
    (base : Cost (F 0) M)
    (lip : ∀ {x d a}, Cost x (2*M) → 0 ≤ a → a ≤ 2*M → Cost d a →
      Cost (F (x+d) - F x - d) (a/2)) : ∃ z, Cost z (2*M) ∧ F z = 0 := by
  refine LatticeExact.solve Cost Cost (AddMonoidHom.id _) F 1 M 1 zero_lt_one hm zero_le_one
    Fits.zero (fun u v => u.add v) (fun u h => u.mono h)
    (Cost.complete hm) (fun u v => u.add v) (fun u h => u.mono h)
    (fun e => cost_separate e) ?_ ?_ ?_ ?_
  · intro x a hx
    simpa using hx
  · intro y b _ hy
    exact ⟨-y,by simpa only [one_mul] using Cost.neg hy,rfl⟩
  · rwa [div_one]
  · simpa only [mul_one,AddMonoidHom.id_apply] using @lip

theorem cost_rec {u b : (Family E)} (hu : Cost u (1/4)) (he : (1+u)*b = 1) :
    Cost b 2 := by
  let F := fun z : (Family E) => z + u*(1+z)
  have base : Cost (F 0) (1/4) := by simpa [F] using hu
  obtain ⟨z,hz,eq⟩ := solve_small F (by norm_num) base (by
    intro x d a _ ha _ hd
    rw [show F (x+d) - F x - d = u*d by unfold F; ring]
    exact (Cost.mul hu hd).mono (by linarith))
  have e : (1+u)*(1+z) = 1 := by
    rw [show (1+u)*(1+z) = 1 + F z by unfold F; ring,eq,add_zero]
  have eb : b = 1+z := by
    calc
      b = (1+u)*(1+z)*b := by rw [e,one_mul]
      _ = (1+u)*b*(1+z) := by ring
      _ = 1+z := by rw [he,one_mul]
  rw [eb]
  exact (Fits.add Cost.one hz).mono (by norm_num)

theorem cost_sqrt {D : (Family E)} (hd : ∀ s x, 0 < eval x (D s))
    (hu : Cost (D^2-1) (1/4)) : Cost (D-1) (1/4) := by
  let u := D^2-1
  let F := fun z : (Family E) => z + (1/2:ℝ) • (z*z - u)
  have base : Cost (F 0) (1/8) := by
    rw [show F 0 = (1/2:ℝ) • (-u) by simp [F]]
    exact (Cost.scale (Cost.neg hu) (1/2)).mono (by norm_num)
  obtain ⟨z,hz,eq⟩ := solve_small F (by norm_num) base (by
    intro x d a hx ha hmax hd'
    rw [show F (x+d) - F x - d = (1/2:ℝ) • (d*(x+x+d)) by
      unfold F
      rw [show x+d+(1/2:ℝ) • ((x+d)*(x+d)-u) - (x+(1/2:ℝ) • (x*x-u)) - d =
        (1/2:ℝ) • ((x+d)*(x+d)-u) - (1/2:ℝ) • (x*x-u) by abel,show d*(x+x+d) = ((x+d)*(x+d)-u) - (x*x-u) by ring]
      exact (smul_sub (1/2:ℝ) (((x+d)*(x+d)-u) : (Family E)) (x*x-u)).symm]
    apply (Cost.scale (Cost.mul hd' ((hx.add hx).add hd')) (1/2)).mono
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hmax)])
  have ed : D-1 = z := by
    funext s
    apply eval_ext
    intro x
    have e := congrArg (fun v : (Family E) => eval x (v s)) eq
    simp only [F,u,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,
      Pi.one_apply,Pi.zero_apply,map_add,map_smul,map_sub,map_mul,map_pow,map_one,map_zero,
      smul_eq_mul] at e ⊢
    have hp := hd s x
    have hl := (abs_le.mp (Cost.eval hz s x)).1
    have r : eval x (D s)^2 = (eval x (z s)+1)^2 := by nlinarith
    have hh := (sq_eq_sq₀ hp.le (by linarith : 0 ≤ eval x (z s)+1)).mp r
    linarith
  rw [ed]
  exact hz.mono (by norm_num)

#print axioms cost_sqrt
#print axioms solve_small
#print axioms cost_rec

end ADM.Quantum.LatticeChart
