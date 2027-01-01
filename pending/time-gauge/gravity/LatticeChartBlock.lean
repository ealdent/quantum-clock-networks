import LatticeChartSource
import LatticeExactEstimate

/-! # The bounded inverse on individual space-amplitude harmonics -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 520000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open LatticeLift
open LatticeTT (removed radial)
open LatticeExact (center trace_record div_record)

/-- The only flat-space geometry used by the inverse. -/
structure Geometry : Prop where
  removedCut : ∀ (p : Lattice) (u : Vec ℝ) (a r : ℝ),
    Cut (tensor p (removed p u a) r)
  unique : ∀ ⦃X Y : Tensor R⦄ ⦃u : Point⦄, Cut X → Cut Y → Sym X → Sym Y →
    pair delta Y = translate u (pair delta X) →
    (∀ j, divT chart Y j = translate u (divT chart X j)) → Y = shifted u X
  scalar : ∀ ⦃z w : Q⦄ ⦃u : Point⦄, (g w).q = shifted u (g z).q → ∀ (d : ℝ) (P : Tensor R),
    scalarEq w d (shifted u P) = translate u (scalarEq z d P)
  vector : ∀ ⦃z w : Q⦄ ⦃u : Point⦄, (g w).q = shifted u (g z).q → ∀ (P : Tensor R) (i : I),
    vectorEq w (shifted u P) i = translate u (vectorEq z P i)

theorem Geometry.removed (G : Geometry) (p : Lattice) (u : Vec ℝ) (a r : ℝ) :
    Complement (tensor p (LatticeTT.removed p u a) r) :=
  ⟨(Correction.removed p u a r).sym,G.removedCut p u a r⟩

abbrev Block (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := Tensor (Term E)

def render (A : (Block E)) : (Mat E) := fun s i j => (A i j).value s

def block (a : (Term E)) (B : Tensor ℝ) (r : ℝ) : (Block E) :=
  fun i j => ⟨a.n,a.p,a.r+r,B i j⟩

theorem render_eq (a : (Term E)) (B : Tensor ℝ) (r : ℝ) (s : E) :
    render (block a B r) s = tensor a.p B (a.n s+a.r+r) := by
  funext i j
  simp only [render,block,Term.value,tensor,add_assoc]

theorem trace_data (a : (Term E)) :
    ∃ u b, diag (removed a.p u b) = a.c ∧ radial a.p (removed a.p u b) = 0 ∧
      ∀ i j, |removed a.p u b i j| ≤ 100 * |a.c| :=
  LatticeExact.trace_data ⟨0,a.p,a.r,a.c⟩

theorem trace_block (G : Geometry) (a : (Term E)) :
    ∃ A : (Block E), (∀ i j, (A i j).mass ≤ 100*a.mass) ∧ ∀ s, Complement (render A s) ∧
      pair delta (render A s) = a.value s ∧ divT chart (render A s) = 0 := by
  obtain ⟨u,b,ht,hd,he⟩ := trace_data a
  refine ⟨block a (removed a.p u b) 0,fun i j => ?_,fun s => ?_⟩
  · simp only [Term.mass,block,Term.size]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (he i j) (Real.exp_pos _).le
  · rw [render_eq,add_zero]
    refine ⟨G.removed _ _ _ _,?_,?_⟩
    · rw [tensor_trace,ht]; rfl
    · funext j
      rw [tensor_div,hd,Pi.zero_apply,zero_smul]
      rfl


theorem center_zero (a : (Term E)) (hp : a.p = 0) (s : E) : center (a.value s) = 0 := by
  have e : a.value s = (a.c*Real.sin (a.n s+a.r)) • (1:R) := by
    apply eval_ext
    intro x
    simp [Term.value,sine_eval,hp,phase,smul_eq_mul]
  rw [center,e,map_smul,avg_one,smul_eq_mul,mul_one,sub_self]

theorem divergence_block (G : Geometry) (a : (Term E)) (l : I) :
    ∃ A : (Block E), (∀ i j, (A i j).mass ≤ 100*a.light) ∧ ∀ s, Complement (render A s) ∧
      pair delta (render A s) = 0 ∧ divT chart (render A s) = spike l (center (a.value s)) := by
  by_cases hp : a.p = 0
  · refine ⟨block a 0 0,fun i j => ?_,fun s => ?_⟩
    · simp only [Term.mass,block,Pi.zero_apply,abs_zero,zero_mul]
      exact mul_nonneg (by norm_num) a.light_nonneg
    · have e : render (block a 0 0) s = 0 := by
        funext i j
        simp [render,block,Term.value]
      rw [e,center_zero _ hp,pair_zero]
      exact ⟨Complement.zero,rfl,by funext j; simp [divT,spike]⟩
  obtain ⟨u,b,ht,hd,he⟩ := div_record hp (-a.c) l
  refine ⟨block a (removed a.p u b) (Real.pi/2),fun i j => ?_,fun s => ?_⟩
  · have h := he i j
    rw [abs_neg] at h
    change |removed a.p u b i j| * Real.exp (‖a.n‖ + a.size) ≤ 100 * a.light
    refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
    dsimp only [Term.mass,Term.light,Term.size]
    exact le_of_eq (by ring)
  · rw [render_eq]
    refine ⟨G.removed _ _ _ _,?_,?_⟩
    · rw [tensor_trace,ht,zero_smul]
    · funext j
      rw [tensor_div,hd,LatticeTT.cosine_quarter,center,Term.value,map_smul,mean_sine hp,
        smul_zero,zero_smul,sub_zero]
      by_cases h : j=l <;> simp [h,spike]

#print axioms trace_block
#print axioms divergence_block
end ADM.Quantum.LatticeChart
