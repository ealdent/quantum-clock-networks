import GowdyUVStep

/-! # Real symplectic frames and pair creation

Only the general two by two transfer matrix and the decomposition
of its real action on x + i p are used from the Gowdy library. -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter
open ADM.Gowdy.UV (Step)
open Real Filter
open scoped Topology
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 220000

def ident : Step := ⟨1,0,0,1⟩

def comp (M N : Step) : Step :=
  ⟨M.a*N.a + M.b*N.c, M.a*N.b + M.b*N.d, M.c*N.a + M.d*N.c, M.c*N.b + M.d*N.d⟩

def rot (θ : ℝ) : Step := ⟨cos θ,sin θ,-sin θ,cos θ⟩

/-- Transfer from the first frame to the second. -/
def transfer (S T : Step) : Step := comp T S.adj

theorem comp_top (M N : Step) (x r : ℝ) :
    (comp M N).top x r = M.top (N.top x r) (N.bot x r) := by
  simp only [comp,Step.top,Step.bot]
  ring

theorem comp_bot (M N : Step) (x r : ℝ) :
    (comp M N).bot x r = M.bot (N.top x r) (N.bot x r) := by
  simp only [comp,Step.top,Step.bot]
  ring

theorem comp_assoc (M N P : Step) : comp (comp M N) P = comp M (comp N P) := by
  simp only [comp]
  congr 1 <;> ring

theorem comp_id (M : Step) : comp M ident = M := by simp [comp,ident]

theorem id_comp (M : Step) : comp ident M = M := by simp [comp,ident]

theorem comp_det (M N : Step) : (comp M N).det = M.det * N.det := by
  simp only [comp,Step.det]
  ring

theorem comp_adj (M N : Step) : (comp M N).adj = comp N.adj M.adj := by
  simp only [comp,Step.adj]
  congr 1 <;> ring

theorem symplectic {M : Step} (h : M.det = 1) (x r y s : ℝ) :
    M.top x r * M.bot y s - M.bot x r * M.top y s = x*s-r*y := by
  unfold Step.top Step.bot
  unfold Step.det at h
  linear_combination (x*s-r*y)*h

theorem left_inverse {M : Step} (h : M.det = 1) : comp M.adj M = ident := by
  unfold Step.det at h
  simp only [comp,Step.adj,ident]
  congr 1 <;> first | ring1 | linear_combination h

theorem right_inverse {M : Step} (h : M.det = 1) : comp M M.adj = ident := by
  unfold Step.det at h
  simp only [comp,Step.adj,ident]
  congr 1 <;> first | ring1 | linear_combination h

theorem rot_det (θ : ℝ) : (rot θ).det = 1 := by
  simp only [Step.det,rot]
  linear_combination sin_sq_add_cos_sq θ

theorem rot_add (θ φ : ℝ) : comp (rot θ) (rot φ) = rot (θ+φ) := by
  simp only [comp,rot,sin_add,cos_add]
  congr 1 <;> ring

theorem rot_adjoint (θ : ℝ) : (rot θ).adj = rot (-θ) := by
  simp [rot,Step.adj]

theorem transfer_det {S T : Step} (hs : S.det = 1) (ht : T.det = 1) :
    (transfer S T).det = 1 := by
  have a : S.adj.det = S.det := by simp only [Step.adj,Step.det]; ring
  rw [transfer,comp_det,a,hs,ht,one_mul]

theorem transfer_self {S : Step} (hs : S.det = 1) : transfer S S = ident :=
  right_inverse hs

theorem transfer_comp (S T U : Step) (ht : T.det = 1) :
    comp (transfer T U) (transfer S T) = transfer S U := by
  rw [transfer,transfer,transfer,comp_assoc,← comp_assoc T.adj,left_inverse ht,id_comp]

theorem transfer_frame {S : Step} (T : Step) (hs : S.det = 1) :
    comp (transfer S T) S = T := by
  rw [transfer,comp_assoc,left_inverse hs,comp_id]

theorem transfer_rot (S T : Step) (θ φ : ℝ) :
    transfer (comp S (rot θ)) (comp T (rot φ)) =
      comp (comp T (rot (φ-θ))) S.adj := by
  rw [transfer,comp_adj,rot_adjoint,← comp_assoc,comp_assoc T,rot_add,sub_eq_add_neg]

theorem beta_comp (M N : Step) :
    (comp M N).beta = M.alpha * N.beta + M.beta * star N.alpha := by
  apply Complex.ext <;> simp [comp,Step.alpha,Step.beta] <;> ring

theorem beta_rot (M : Step) (θ : ℝ) : ‖(comp M (rot θ)).beta‖ = ‖M.beta‖ := by
  have hz : (rot θ).beta = 0 := by apply Complex.ext <;> simp [rot,Step.beta]
  have hn : ‖(rot θ).alpha‖ = 1 := by
    have e := (rot θ).canonical_relation
    rw [hz,norm_zero,rot_det] at e
    nlinarith [norm_nonneg (rot θ).alpha]
  rw [beta_comp,hz,mul_zero,zero_add,norm_mul,norm_star,hn,mul_one]

theorem alpha_le {M : Step} (h : M.det = 1) : ‖M.alpha‖ ≤ 1 + ‖M.beta‖ := by
  have e := M.canonical_relation
  rw [h] at e
  nlinarith [norm_nonneg M.beta]

theorem beta_le {M N : Step} (hm : M.det = 1) (hn : N.det = 1) :
    ‖(comp M N).beta‖ ≤ (1+‖M.beta‖)*‖N.beta‖ + ‖M.beta‖*(1+‖N.beta‖) := by
  rw [beta_comp]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_star]
  exact add_le_add (mul_le_mul_of_nonneg_right (alpha_le hm) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (alpha_le hn) (norm_nonneg _))

theorem transfer_upper {S T : Step} (hs : S.det = 1) (ht : T.det = 1) :
    ‖(transfer S T).beta‖ ≤ ‖S.beta‖ + ‖T.beta‖ + 2 * ‖S.beta‖ * ‖T.beta‖ := by
  have h : S.adj.det = 1 := by
    unfold Step.det at hs
    simp only [Step.adj,Step.det]
    linear_combination hs
  have e := beta_le ht h
  rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp S.adj_beta_sq] at e
  unfold transfer
  linarith

theorem transfer_lower {S T : Step} (hs : S.det = 1) (ht : T.det = 1) :
    ‖T.beta‖ - ‖S.beta‖ ≤ ‖(transfer S T).beta‖ * (1+2*‖S.beta‖) := by
  have e := beta_le (transfer_det hs ht) hs
  rw [transfer_frame T hs] at e
  linarith

#print axioms symplectic
#print axioms transfer_comp
#print axioms beta_comp
#print axioms beta_rot
#print axioms transfer_upper
#print axioms transfer_lower

end ADM.Quantum.HJ.Flow.DeSitter
