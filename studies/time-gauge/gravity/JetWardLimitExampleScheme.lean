import JetWardLimitExampleBase

/-! # Strictly local smearing and regulator weights -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated.Example
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000

def L : R →ₗ[ℝ] Module.End ℝ V where
  toFun f := eval 0 f • X + eval 0 (d f) • Y
  map_add' f g := by simp only [map_add,add_smul]; abel
  map_smul' a f := by simp [map_smul,smul_add,smul_smul]

theorem L_apply (f : R) (v : V) : L f v = eval 0 f • X v + eval 0 (d f) • Y v := rfl

theorem L_one : L 1 = X := by
  ext v
  simp [L_apply,d_one]

theorem L_sin : L s = Y := by
  ext v
  simp [L_apply,ds,s,c]

theorem L_symm (f : R) (v w : V) : ⟪L f v,w⟫_ℝ = ⟪v,L f w⟫_ℝ := by
  simp only [L_apply,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,symm_X,symm_Y]

theorem L_vac (f : R) : L f vac = 0 := by simp [L_apply,vac_X,vac_Y]

theorem J_L (f : R) : J (L f low) = L f (J low) := by
  simp only [L_apply,map_add,map_smul,J_X,J_Y]

def det (f g : R) := eval 0 f * eval 0 (d g) - eval 0 (d f) * eval 0 g

theorem comm (f g : R) : L f * L g - L g * L f = det f g • J := by
  apply LinearMap.ext
  intro v
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.mul_apply,L_apply,
    map_add,map_smul,J,det]
  module

theorem away (f : R) (h : (0:Point) ∉ tsupport (fun x => eval x f)) :
    L f = 0 := by
  have he := notMem_tsupport_iff_eventuallyEq.mp h
  have h0 : eval 0 f = 0 := he.eq_of_nhds
  have h1 : eval 0 (d f) = 0 := by
    change eval 0 (chart.d 0 f) = 0
    rw [d_eval,he.fderiv_eq]
    simp
  apply LinearMap.ext
  intro v
  simp only [L_apply,h0,h1,zero_smul,zero_add,LinearMap.zero_apply]

def N (n : ℕ) := (n:ℝ) + 1
def α (n : ℕ) := ((N n)^3)⁻¹
def seed (n : ℕ) : V := Real.sqrt (1 - (α n)^2) • vac + α n • low

theorem one_le (n : ℕ) : 1 ≤ N n := by unfold N; simp
theorem pos (n : ℕ) : 0 < N n := zero_lt_one.trans_le (one_le n)
theorem α_pos (n : ℕ) : 0 < α n := inv_pos.mpr (pow_pos (pos _) _)
theorem α_small (n : ℕ) : α n ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le n))

theorem seed_unit (n : ℕ) : ‖seed n‖ = 1 := by
  have he : 0 ≤ 1 - (α n)^2 := sub_nonneg.mpr (pow_le_one₀ (α_pos n).le (α_small n))
  have h : ‖seed n‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,seed]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,unit_vac,unit_low,orthogonal,
      show ⟪low,vac⟫_ℝ = 0 from (real_inner_comm _ _).trans orthogonal]
    nlinarith [Real.sq_sqrt he]
  nlinarith [norm_nonneg (seed n)]

def A : Scheme (fun _ => V) := fun n =>
  { seed := seed n
    H := N n • L
    symm := by
      intro f v w
      simp only [LinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right,L_symm] }

theorem H (n : ℕ) (f : R) (v : V) : (A n).H f v = N n • L f v := rfl

theorem exact_local (n : ℕ) (f g : R)
    (h : Disjoint (tsupport (fun x => eval x f)) (tsupport (fun x => eval x g))) :
    (A n).bracket f g = 0 := by
  apply LinearMap.ext
  intro v
  by_cases hf : (0:Point) ∈ tsupport (fun x => eval x f)
  · have hg := Set.disjoint_left.mp h hf
    simp [Stage.bracket_apply,H,away g hg]
  · simp [Stage.bracket_apply,H,away f hf]

theorem weak_at (k l : ℕ) : WeakAt A k l := by
  intro f g h v w _ _
  simp only [exact_local _ f g h,LinearMap.zero_apply,inner_zero_right]
  exact tendsto_const_nhds

theorem weak_local : WeakLocal A := ⟨weak_at _ _,weak_at _ _,weak_at _ _⟩


theorem smeared : Smeared A := by
  intro n v w ε he
  let B := |⟪v,X w⟫_ℝ|
  let C := |⟪v,Y w⟫_ℝ|
  have hb : 0 ≤ B := abs_nonneg _
  have hc : 0 ≤ C := abs_nonneg _
  have hn := pos n
  let δ := ε / (N n * (B+C) + 1)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨1,δ,hd,fun f hf => ?_⟩
  have h₀ : |eval 0 f| ≤ δ := by
    change ‖f.val 0‖ ≤ δ
    simpa only [jet,norm_iteratedFDeriv_zero] using hf 0 (by decide) 0
  have h₁ : |eval 0 (d f)| ≤ δ := by
    change ‖(chart.d 0 f).val 0‖ ≤ δ
    simpa only [jet,norm_iteratedFDeriv_zero] using hf.down 0 0 le_rfl 0
  have heq : (N n * (B+C) + 1) * δ = ε :=
    mul_div_cancel₀ _ (by positivity : N n * (B+C) + 1 ≠ 0)
  change |⟪v,(A n).H f w⟫_ℝ| < ε
  rw [H,L_apply,real_inner_smul_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,abs_mul,abs_of_pos hn]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_add_le _ _) hn.le) ?_
  rw [abs_mul,abs_mul]
  have hl : |eval 0 f| * B + |eval 0 (d f)| * C ≤ δ*B+δ*C :=
    add_le_add (mul_le_mul_of_nonneg_right h₀ hb) (mul_le_mul_of_nonneg_right h₁ hc)
  exact (mul_le_mul_of_nonneg_left hl hn.le).trans_lt (by nlinarith)

def base : Stage V := ⟨low,L,L_symm⟩

theorem first (n : ℕ) (f : R) :
    (A n).H f (A n).seed = (N n * α n) • L f low := by
  rw [H]
  change N n • L f (seed n) = _
  rw [seed,map_add,map_smul,map_smul,L_vac,smul_zero,zero_add,smul_smul]

theorem word (n : ℕ) (f : R) (v : List R) :
    (A n).word (f::v) = (N n ^ (f::v).length * α n) • base.word (f::v) := by
  induction v generalizing f with
  | nil => simpa only [List.length_cons,List.length_nil,zero_add,pow_one] using first n f
  | cons g v ih =>
    rw [Stage.word,H,ih,map_smul,smul_smul,show (f::g::v).length = (g::v).length+1 from rfl,pow_succ' _ (g::v).length,
      mul_assoc]
    rfl

theorem cap (k : ℕ) (hk : k ≤ 3) : WordCap A k := by
  rintro (_|⟨f,v⟩) he
  · exact ⟨1,zero_le_one,fun n => (seed_unit n).le⟩
  · refine ⟨‖base.word (f::v)‖,norm_nonneg _,fun n => ?_⟩
    change ‖(A n).word (f::v)‖ ≤ _
    rw [word,norm_smul,Real.norm_of_nonneg (mul_nonneg (pow_nonneg (pos n).le _) (α_pos n).le)]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [he,α,← div_eq_mul_inv,div_le_one (pow_pos (pos _) _)]
    exact pow_le_pow_right₀ (one_le n) hk

#print axioms smeared
#print axioms cap
#print axioms exact_local
#print axioms seed_unit
#print axioms comm
end ADM.Quantum.JetWard.Regulated.Example
