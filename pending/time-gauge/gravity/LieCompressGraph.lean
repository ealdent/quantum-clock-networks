import LieCompressGroupsLimit
import LieCompressForms

/-! # An exact test for strong convergence of the generator images -/
noncomputable section
namespace ADM.Quantum.LieCompress
open Matrix
open scoped BigOperators Matrix ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2500

open scoped InnerProductSpace Matrix.Norms.L2Operator Topology
open Filter
open ContinuousLinearMap (adjoint adjoint_inner_right adjoint_inner_left)
open NormedSpace (exp)

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  {I : Type} [Fintype I] [DecidableEq I] {ι : Type}


/-- An upper bound by the candidate limit energy, with arbitrarily small slack.
A larger finite bound does not suffice. -/
def NoLoss (f : ℕ → X) (x : X) :=
  ∀ δ > (0:ℝ), ∀ᶠ n in atTop, ‖f n‖^2 ≤ ‖x‖^2 + δ

omit [CompleteSpace X] in
theorem no_loss_iff (b : HilbertBasis ℕ ℂ X) {f : ℕ → X} {x : X}
    (h : ∀ i, Tendsto (fun n => ⟪b i,f n⟫_ℂ) atTop (𝓝 ⟪b i,x⟫_ℂ)) :
    NoLoss f x ↔ Tendsto f atTop (𝓝 x) := by
  constructor
  · intro he
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    obtain ⟨s,hs⟩ := ((b.hasSum_repr x).eventually
      (Metric.ball_mem_nhds x (show 0 < δ/4 by positivity))).exists
    let y := ∑ i ∈ s, b.repr x i • b i
    have hy : ‖y-x‖ < δ/4 := by rwa [← dist_eq_norm]
    have hm : Tendsto (fun n => ⟪y,f n⟫_ℂ) atTop (𝓝 ⟪y,x⟫_ℂ) := by
      simp only [y,sum_inner,inner_smul_left]
      exact tendsto_finset_sum s fun i _ => (h i).const_mul _
    have hp : Tendsto (fun n => ‖y‖^2 - 2*(⟪y,f n⟫_ℂ).re + ‖x‖^2)
        atTop (𝓝 (‖y-x‖^2)) := by
      rw [norm_sub_sq (𝕜:=ℂ)]
      exact (tendsto_const_nhds.sub
        ((Complex.continuous_re.tendsto _ |>.comp hm).const_mul 2)).add_const _
    have hl : ‖y-x‖^2 < δ^2/8 := by nlinarith only [hy,hδ,norm_nonneg (y-x)]
    filter_upwards [hp.eventually (gt_mem_nhds hl),he (δ^2/8) (by positivity)] with n hn he'
    have hu : ‖y-f n‖ < δ/2 := by
      have hv := norm_sub_sq (𝕜:=ℂ) y (f n)
      change ‖y‖^2 - 2*RCLike.re ⟪y,f n⟫_ℂ + ‖x‖^2 < δ^2/8 at hn
      nlinarith only [hn,he',hv,hδ]
    rw [dist_eq_norm]
    rw [norm_sub_rev] at hu
    linarith only [norm_sub_le_norm_sub_add_norm_sub (f n) y x,hu,hy,hδ]
  intro ht δ hδ
  exact ((ht.norm.pow 2).eventually (gt_mem_nhds
    (show ‖x‖^2 < ‖x‖^2 + δ by linarith))).mono fun _ hn => hn.le

def Bracket.dagger : Bracket ι → Bracket ι
  | gen a => gen a
  | comm p q => comm (dagger q) (dagger p)

theorem Bracket.dagger_operator (q : Bracket ι) {A : ι → Op X}
    (hA : ∀ i, IsSelfAdjoint (A i)) :
    adjoint (q.operator A) = q.dagger.operator A := by
  induction q with
  | gen i => exact (hA i).adjoint_eq
  | comm p q hp hq =>
    rw [operator,dagger,operator,← ContinuousLinearMap.star_eq_adjoint,star_sub,StarMul.star_mul,StarMul.star_mul,
      ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.star_eq_adjoint,hp,hq]

variable {b : HilbertBasis ℕ ℂ X} {T : Bracket ι → Mat ℕ} {U R : ℕ → ι → Op X}

theorem Matches.graph (h : Matches b T U R) (q : Bracket ι) (j : ℕ) {x : X}
    (hx : ∀ i, T q i j = ⟪b i,x⟫_ℂ)
    (he : NoLoss (fun n => q.operator (R n) (b j)) x) :
    Tendsto (fun n => q.operator (R n) (b j)) atTop (𝓝 x) := by
  apply (no_loss_iff b _).mp he
  intro i
  rw [← hx]
  exact tendsto_const_nhds.congr' ((h.entries q i j).mono fun _ hn => hn.symm)

/-- The two lower-degree images and their formal adjoints suffice. There
is no appeal to an unproved common domain for products of limit operators. -/
theorem Matches.forced_bracket (h : Matches b T U R) (p q : Bracket ι) (i j : ℕ)
    (Y : Bracket ι → ℕ → X)
    (hy : ∀ r ∈ ({p.dagger,q.dagger,p,q} : Set (Bracket ι)), ∀ k l,
      T r k l = ⟪b k,Y r l⟫_ℂ)
    (he : ∀ r ∈ ({p.dagger,q.dagger,p,q} : Set (Bracket ι)), ∀ l,
      NoLoss (fun n => r.operator (R n) (b l)) (Y r l)) :
    T (.comm p q) i j =
      ⟪Y p.dagger i,Y q j⟫_ℂ - ⟪Y q.dagger i,Y p j⟫_ℂ := by
  have hg (r) (hr : r ∈ ({p.dagger,q.dagger,p,q} : Set (Bracket ι))) (l) :=
    h.graph r l (fun k => hy r hr k l) (he r hr l)
  have hh := ((hg p.dagger (by simp) i).inner (𝕜:=ℂ) (hg q (by simp) j)).sub
    ((hg q.dagger (by simp) i).inner (𝕜:=ℂ) (hg p (by simp) j))
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hh ?_
  filter_upwards [h.entries (.comm p q) i j] with n hn
  rw [Bracket.operator,ContinuousLinearMap.sub_apply,inner_sub_right,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,← adjoint_inner_left,← adjoint_inner_left (q.operator (R n)) _ (b i),
    p.dagger_operator (h.hermitian n),q.dagger_operator (h.hermitian n)] at hn
  exact hn.symm

#print axioms NoLoss
#print axioms no_loss_iff
#print axioms Bracket.dagger
#print axioms Bracket.dagger_operator
#print axioms Matches.graph
#print axioms Matches.forced_bracket
end ADM.Quantum.LieCompress
