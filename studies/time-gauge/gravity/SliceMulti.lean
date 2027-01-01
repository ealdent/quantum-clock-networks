import SliceMultiBase
import SliceBinaryGenFactor

/-! # Finite-frame closure and the exact binary defect -/
noncomputable section
namespace ADM.Slice.Multi
open Pair Sample
open Sample.Binary (weights)
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Finset X} {N M : X → ℝ} {B C : X → X}

private theorem post_zero_op {f : Frame} (Ψ : ↥(domain f S E)) :
    post f S (0 : Op E) Ψ = 0 := Subtype.ext (funext fun _ => rfl)

section Finite
variable {ι : Type*} [Fintype ι] (F : ι → Frame) (i₀ : ι) (P : ι → Op E)
  (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B)
  (hm : Regular S ℝ M) (hc : Regular S X C)

/-- Ordinary ordered products with both derivatives taken on a single branch. -/
def diagonal : Module.End ℂ ↥(domain (chart F i₀) S E) :=
  ∑ i, (post (chart F i₀) S (P i) : Module.End ℂ ↥(domain (chart F i₀) S E)) *
    (branch F i₀ E i h hn hb * branch F i₀ E i h hm hc)

theorem diagonal_bracket :
    diagonal F i₀ P h hn hb hm hc - diagonal F i₀ P h hm hc hn hb =
      raised F i₀ P h hn hb hm hc := by
  apply LinearMap.ext
  intro Ψ
  rw [diagonal,diagonal,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.sum_apply,
    ← Finset.sum_sub_distrib,raised_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Module.End.mul_apply]
  rw [← map_sub]
  exact congrArg (post (chart F i₀) S (P i)) (LinearMap.congr_fun
    (branch_bracket F i₀ E i h hn hb hm hc) Ψ)

variable [DecidableEq ι] (hp : ∀ i j, P i * P j = if i = j then P i else 0)
include hp

/-- Selecting a sector of an arbitrary section commutes with evolution
by the matching frame generator. -/
theorem select (i : ι) (Ψ : ↥(domain (chart F i₀) S E)) :
    post (chart F i₀) S (P i) (gen F i₀ P h hn hb Ψ) =
      branch F i₀ E i h hn hb (post (chart F i₀) S (P i) Ψ) := by
  rw [gen_apply,map_sum,Finset.sum_eq_single i]
  · change post (chart F i₀) S (P i * P i) _ = _
    rw [hp,if_pos rfl]
    exact post_generator (P i) h (point F i₀ i hn hb) Ψ
  · intro j _ hj
    change post (chart F i₀) S (P i * P j) _ = _
    rw [hp,if_neg (Ne.symm hj),post_zero_op]
  · exact fun hi => (hi (Finset.mem_univ i)).elim

theorem gen_mul_diagonal :
    gen F i₀ P h hn hb * gen F i₀ P h hm hc = diagonal F i₀ P h hn hb hm hc := by
  apply LinearMap.ext
  intro Ψ
  rw [gen_mul_apply,diagonal,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [hp,if_pos rfl]
    rfl
  · intro j _ hj
    rw [hp,if_neg (Ne.symm hj),post_zero_op]
  exact fun hi => (hi (Finset.mem_univ i)).elim

/-- The exact deformation algebra on the full common test space. The
algebraic idempotents need not be self-adjoint or sum to the identity. -/
theorem hypersurface :
    gen F i₀ P h hn hb * gen F i₀ P h hm hc -
      gen F i₀ P h hm hc * gen F i₀ P h hn hb =
      raised F i₀ P h hn hb hm hc := by
  rw [gen_mul_diagonal F i₀ P h hn hb hm hc hp,gen_mul_diagonal F i₀ P h hm hc hn hb hp,
    diagonal_bracket]

end Finite

section Two
variable (F : Bool → Frame) (i₀ : Bool) (Q : Op E)
  (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B)
  (hm : Regular S ℝ M) (hc : Regular S X C)

theorem projective (hq : Q * Q = Q) :
    gen F i₀ (weights Q) h hn hb * gen F i₀ (weights Q) h hm hc -
      gen F i₀ (weights Q) h hm hc * gen F i₀ (weights Q) h hn hb =
      raised F i₀ (weights Q) h hn hb hm hc := by
  apply hypersurface
  rintro (_|_) (_|_) <;> simp [weights,mul_sub,sub_mul,hq]

def contrast (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B) :
    Module.End ℂ ↥(domain (chart F i₀) S E) :=
  branch F i₀ E false h hn hb - branch F i₀ E true h hn hb

def anomaly : Module.End ℂ ↥(domain (chart F i₀) S E) :=
  gen F i₀ (weights Q) h hn hb * gen F i₀ (weights Q) h hm hc -
    gen F i₀ (weights Q) h hm hc * gen F i₀ (weights Q) h hn hb -
    raised F i₀ (weights Q) h hn hb hm hc

private theorem ordered_algebra (Z : Bool → Bool → E) :
    (∑ i, ∑ j, (weights Q i * weights Q j) (Z i j)) =
      (∑ i, weights Q i (Z i i)) -
        (Q-Q*Q) ((Z false false - Z true false) - (Z false true - Z true true)) := by
  simp only [Fintype.sum_bool,weights,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,map_sub]
  abel

theorem ordered :
    gen F i₀ (weights Q) h hn hb * gen F i₀ (weights Q) h hm hc =
      diagonal F i₀ (weights Q) h hn hb hm hc -
      (post (chart F i₀) S (Q-Q*Q) : Module.End ℂ ↥(domain (chart F i₀) S E)) *
        (contrast F i₀ E h hn hb * contrast F i₀ E h hm hc) := by
  apply LinearMap.ext
  intro Ψ
  rw [gen_mul_apply,LinearMap.sub_apply,diagonal,LinearMap.sum_apply]
  apply Subtype.ext
  funext A
  simp only [contrast,Module.End.mul_apply,LinearMap.sub_apply,map_sub,
    Submodule.coe_sub,Submodule.coe_sum,Pi.sub_apply,Finset.sum_apply,post_apply]
  simpa only [map_sub] using (ordered_algebra Q fun i j =>
    (branch F i₀ E i h hn hb (branch F i₀ E j h hm hc Ψ)).val A)

theorem factor :
    anomaly F i₀ Q h hn hb hm hc =
      -((post (chart F i₀) S (Q-Q*Q) : Module.End ℂ ↥(domain (chart F i₀) S E)) *
        (contrast F i₀ E h hn hb * contrast F i₀ E h hm hc -
         contrast F i₀ E h hm hc * contrast F i₀ E h hn hb)) := by
  rw [anomaly,ordered F i₀ Q h hn hb hm hc,ordered F i₀ Q h hm hc hn hb,
    ← diagonal_bracket F i₀ (weights Q) h hn hb hm hc]
  apply LinearMap.ext
  intro Ψ
  simp only [LinearMap.sub_apply,LinearMap.neg_apply,Module.End.mul_apply,map_sub]
  abel

end Two

#print axioms select
#print axioms diagonal_bracket
#print axioms hypersurface
#print axioms projective
#print axioms ordered
#print axioms factor
end ADM.Slice.Multi
