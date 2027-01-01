import LatticeExactSums
import LatticeExactEstimate

/-! # The bounded inverse on individual space-amplitude harmonics -/
noncomputable section
namespace ADM.Quantum.LatticeExact
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 520000
open LatticeLift
open LatticeTT (removed radial)

abbrev Block := Tensor Term

def render (A : Block) : Mat := fun s i j => (A i j).value s

def block (a : Term) (B : Tensor ℝ) (r : ℝ) : Block :=
  fun i j => ⟨a.n,a.p,a.r+r,B i j⟩

theorem render_eq (a : Term) (B : Tensor ℝ) (r s : ℝ) :
    render (block a B r) s = tensor a.p B ((a.n:ℝ)*s+a.r+r) := by
  funext i j
  simp only [render,block,Term.value,tensor,add_assoc]

theorem trace_data (a : Term) :
    ∃ u b, diag (removed a.p u b) = a.c ∧ radial a.p (removed a.p u b) = 0 ∧
      ∀ i j, |removed a.p u b i j| ≤ 100 * |a.c| := by
  by_cases hp : a.p = 0
  · rw [hp]
    refine ⟨0,a.c/3,?_,?_,?_⟩
    · rw [LatticeTT.removed_trace]
      simp [LatticeTT.moment]
      ring
    · funext j
      simp [radial]
    · intro i j
      by_cases hi : i=j <;> simp [removed,LatticeTT.longitudinal,delta,hi,abs_div]
      all_goals linarith [abs_nonneg a.c]
  exact trace_record hp _

theorem trace_block (a : Term) :
    ∃ A : Block, (∀ i j, (A i j).mass ≤ 100*a.mass) ∧ ∀ s, Correction (render A s) ∧
      pair delta (render A s) = a.value s ∧ divT chart (render A s) = 0 := by
  obtain ⟨u,b,ht,hd,he⟩ := trace_data a
  refine ⟨block a (removed a.p u b) 0,fun i j => ?_,fun s => ?_⟩
  · simp only [Term.mass,block,Term.size]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (he i j) (Real.exp_pos _).le
  · rw [render_eq,add_zero]
    refine ⟨Correction.removed _ _ _ _,?_,?_⟩
    · rw [tensor_trace,ht]; rfl
    · funext j
      rw [tensor_div,hd,Pi.zero_apply,zero_smul]
      rfl

def center (a : R) := a - avg a • (1:R)

theorem center_zero (a : Term) (hp : a.p = 0) (s : ℝ) : center (a.value s) = 0 := by
  have e : a.value s = (a.c*Real.sin ((a.n:ℝ)*s+a.r)) • (1:R) := by
    apply eval_ext
    intro x
    simp [Term.value,sine_eval,hp,phase,smul_eq_mul]
  rw [center,e,map_smul,avg_one,smul_eq_mul,mul_one,sub_self]

theorem divergence_block (a : Term) (l : I) :
    ∃ A : Block, (∀ i j, (A i j).mass ≤ 100*a.light) ∧ ∀ s, Correction (render A s) ∧
      pair delta (render A s) = 0 ∧ divT chart (render A s) = spike l (center (a.value s)) := by
  by_cases hp : a.p = 0
  · refine ⟨block a 0 0,fun i j => ?_,fun s => ?_⟩
    · simp only [Term.mass,block,Pi.zero_apply,abs_zero,zero_mul]
      exact mul_nonneg (by norm_num) a.light_nonneg
    · have e : render (block a 0 0) s = 0 := by
        funext i j
        simp [render,block,Term.value]
      rw [e,center_zero _ hp,pair_zero]
      exact ⟨Correction.zero,rfl,by funext j; simp [divT,spike]⟩
  obtain ⟨u,b,ht,hd,he⟩ := div_record hp (-a.c) l
  refine ⟨block a (removed a.p u b) (Real.pi/2),fun i j => ?_,fun s => ?_⟩
  · have h := he i j
    rw [abs_neg] at h
    change |removed a.p u b i j| * Real.exp (|(a.n:ℝ)| + a.size) ≤ 100 * a.light
    refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
    dsimp only [Term.mass,Term.light,Term.size]
    exact le_of_eq (by ring)
  · rw [render_eq]
    refine ⟨Correction.removed _ _ _ _,?_,?_⟩
    · rw [tensor_trace,ht,zero_smul]
    · funext j
      rw [tensor_div,hd,LatticeTT.cosine_quarter,center,Term.value,map_smul,mean_sine hp,
        smul_zero,zero_smul,sub_zero]
      by_cases h : j=l <;> simp [h,spike]

#print axioms trace_block
#print axioms divergence_block
end ADM.Quantum.LatticeExact
