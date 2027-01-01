import ScalarWardMatrix

/-! # A normalized sequence of scalar-lapse systems -/
noncomputable section
namespace ADM.Quantum.ScalarWard.Four
open JetWard JetWard.Regulated TorusSpace Filter Electric
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 2200000

def N (n : ℕ) : ℝ := n + 1
def δ (n : ℕ) : ℝ := (N n)⁻¹
theorem N_pos (n : ℕ) : 0 < N n := by unfold N; positivity
theorem δ_limit : Tendsto δ atTop (𝓝 0) := by
  have h : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun n => (show (n:ℝ) ≤ N n by unfold N; linarith))
      tendsto_natCast_atTop_atTop
  exact h.inv_tendsto_atTop

def H (n : ℕ) : R →ₗ[ℝ] Module.End ℝ V :=
  (δ n)^6 • b₀ + N n • b₁ + (N n)^2 • b₂ + (N n)^3 • b₃

theorem H_apply (n : ℕ) (f : R) (x : V) :
    H n f x = (δ n)^6 • b₀ f x + N n • b₁ f x +
      (N n)^2 • b₂ f x + (N n)^3 • b₃ f x := rfl

def coeff (n : ℕ) (x y : V) :=
  ((δ n)^6 * bottom x) • (upper y).1 +
    N n • (-chart.div ((blend x).1 • (upper y).2.1)) +
    (N n)^2 • (-chart.div (Electric.cross (blend x).2.1 (upper y).2.2)) +
    ((N n)^3 * roof x) • (-chart.div (blend y).2.2)

theorem H_matrix (n : ℕ) (f : R) (x y : V) :
    ⟪H n f x,y⟫_ℝ = avg (f * (coeff n x y + coeff n y x)) := by
  simp only [H_apply,inner_add_left,real_inner_smul_left,matrix_zero,matrix_one,
    matrix_two,matrix_three,dot_flux,coeff,mul_add,mul_smul_comm,map_add,map_smul,smul_eq_mul]
  ring

theorem H_symm (n : ℕ) (f : R) (x y : V) :
    ⟪H n f x,y⟫_ℝ = ⟪x,H n f y⟫_ℝ := by
  rw [real_inner_comm _ x,H_matrix,H_matrix,add_comm]

def vac := mk 1 0 0 0
def top (r : ℝ) := mk 0 0 0 r

def A : Scheme (fun _ => V) := fun n => ⟨vac,H n,H_symm n⟩

theorem unit : ‖vac‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [← real_inner_self_eq_norm_sq,metric_eq,vac,form,dot]

theorem top_norm (r : ℝ) : ‖top r‖ = |r| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,sq_abs]
  simp [metric_eq,top,form,dot,sq]

theorem avg_small (g : R) : Small (fun f => avg (f*g)) := by
  intro ε he
  obtain ⟨C,hC,hb⟩ := jet_bound 0 g
  let η := ε / (C+1)
  have hη : 0 < η := div_pos he (by positivity)
  refine ⟨0,η,hη,fun f hf => ?_⟩
  have h (x : Point) : |eval x (f*g)| < ε := by
    have h₀ : |eval x f| ≤ η := by
      change ‖f.val x‖ ≤ η
      simpa only [jet,norm_iteratedFDeriv_zero] using hf 0 le_rfl x
    have h₁ : |eval x g| ≤ C := by
      change ‖g.val x‖ ≤ C
      simpa only [jet,norm_iteratedFDeriv_zero] using hb x
    rw [map_mul,abs_mul]
    exact (mul_le_mul h₀ h₁ (abs_nonneg _) hη.le).trans_lt
      ((mul_lt_mul_of_pos_left (lt_add_one C) hη).trans_eq
        (div_mul_cancel₀ ε (by positivity : C+1≠0)))
  have lo := avg_pos (ε • (1:R) + f*g) (fun y => by
    rw [map_add,map_smul,map_one,smul_eq_mul,mul_one]
    linarith [(abs_lt.mp (h y)).1])
  have hi := avg_pos (ε • (1:R) - f*g) (fun y => by
    rw [map_sub,map_smul,map_one,smul_eq_mul,mul_one]
    exact sub_pos.mpr (abs_lt.mp (h y)).2)
  rw [map_add,map_smul,avg_one,smul_eq_mul,mul_one] at lo
  rw [map_sub,map_smul,avg_one,smul_eq_mul,mul_one] at hi
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem smeared : Smeared A := by
  intro n v w
  change Small (fun f => ⟪v,H n f w⟫_ℝ)
  simp_rw [real_inner_comm _ v,H_matrix]
  exact avg_small _

#print axioms H_matrix
#print axioms unit
#print axioms smeared
end ADM.Quantum.ScalarWard.Four
