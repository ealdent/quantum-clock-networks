import GraphKinematicsStrip

/-! # A necessary closability condition for inserting a potential -/
noncomputable section
namespace ADM.GraphKinematics
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

open scoped ComplexConjugate

variable {D E : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]


namespace Positions
variable (s : Positions D E) (q : Tensor D) (W : s.Potential) {H : s.Operator}

/-- Minimal adjoint-domain test. No assumption on the range of H. -/
def Accepts (H : s.Operator) (x : E) := ∃ y : E,
  ∀ b : D, ⟪x,H (s.insertion b)⟫_ℂ = ⟪y,s.J b⟫_ℂ

theorem accepts_extension (A : LinearPMap ℂ E E)
    (ha : A.IsFormalAdjoint A) (hg : s.closedGraph H ⊆ A.graph)
    {x : E} (hx : x ∈ A.domain) : s.Accepts H x := by
  let v : A.domain := ⟨x,hx⟩
  refine ⟨A v,fun b => ?_⟩
  obtain ⟨w,h₁,h₂⟩ := A.mem_graph_iff.mp (hg (subset_closure ⟨s.insertion b,rfl⟩))
  change w.val = s.J b at h₁
  change A w = H (s.insertion b) at h₂
  rw [←h₁,←h₂]
  exact (ha v w).symm

/-- To identify the vertical derivative of an extra observable x,
only these first-order limits of real test approximants are needed. -/
structure Variation (x : E) (d : D → E) where
  f : ℕ → D
  real : ∀ n, star (f n) = f n
  value : Tendsto (fun n => s.J (f n)) atTop (𝓝 x)
  y : E
  potential : Tendsto (fun n => W.V (f n)) atTop (𝓝 y)
  gradient : ∀ b, Tendsto (fun n => s.J (q.G (f n) b)) atTop (𝓝 (d b))

namespace Variation
variable {s q W} {x : E} {d : D → E} (v : s.Variation q W x d)
include v

theorem dual (h : s.Develops q W H) (b : D) :
    ⟪x,H (s.insertion b)⟫_ℂ = ⟪s.J 1,d b⟫_ℂ + ⟪v.y,s.J b⟫_ℂ := by
  apply tendsto_nhds_unique (v.value.inner (𝕜:=ℂ) (tendsto_const_nhds (x:=H (s.insertion b))))
  have ht := ((tendsto_const_nhds (x:=s.J 1)).inner (𝕜:=ℂ) (v.gradient b)).add
    (v.potential.inner (tendsto_const_nhds (x:=s.J b)))
  apply ht.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [←show ⟪H (s.insertion (v.f n)),s.J b⟫_ℂ =
    ⟪s.J (v.f n),H (s.insertion b)⟫_ℂ from h.symm (s.insertion (v.f n)) (s.insertion b),
    Develops.eval s q W h,v.real]
  rfl

theorem derivation (a b : D) :
    ⟪s.J 1,d (a*b)⟫_ℂ = ⟪s.J (star a),d b⟫_ℂ + ⟪s.J (star b),d a⟫_ℂ := by
  apply tendsto_nhds_unique ((tendsto_const_nhds (x:=s.J 1)).inner (𝕜:=ℂ) (v.gradient (a*b)))
  have ht := ((tendsto_const_nhds (x:=s.J (star a))).inner (𝕜:=ℂ) (v.gradient b)).add
    ((tendsto_const_nhds (x:=s.J (star b))).inner (𝕜:=ℂ) (v.gradient a))
  apply ht.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [s.pair,s.pair,s.pair,star_star,star_star,star_one,one_mul,q.prod_right,map_add]

/-- Adjoint membership forces weak decay of the vertical derivative
on *complex* tests that vanish after each fixed position weight. -/
theorem weak (h : s.Develops q W H) (hx : s.Accepts H x) {f : ℕ → D}
    (hv : ∀ p, Tendsto (fun n => s.J (p * f n)) atTop (𝓝 0))
    (a : D) : Tendsto (fun n => ⟪s.J a,d (f n)⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨u,hu⟩ := hx
  have ht : Tendsto (fun n => s.J (f n)) atTop (𝓝 0) := by simpa using hv 1
  have hz : Tendsto (fun n => s.J (star (f n))) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    apply Tendsto.congr' _ (show Tendsto (fun n => ‖s.J (f n)‖) atTop (𝓝 0)
      from by simpa using ht.norm)
    filter_upwards with n
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [←inner_self_eq_norm_sq (𝕜:=ℂ),←inner_self_eq_norm_sq (𝕜:=ℂ),s.pair,s.pair,star_star,mul_comm]
  have h₁ := ((tendsto_const_nhds (x:=u-v.y)).inner (𝕜:=ℂ) (hv (star a))).sub
    (hz.inner (tendsto_const_nhds (x:=d (star a))))
  simp only [inner_zero_right,inner_zero_left,sub_zero] at h₁
  apply h₁.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [inner_sub_left,←hu,v.dual h,v.derivation,star_star]
  abel

/-- In particular a strong limit of the derivatives must vanish. -/
theorem closable (h : s.Develops q W H) (hx : s.Accepts H x) {f : ℕ → D}
    (hv : ∀ p, Tendsto (fun n => s.J (p * f n)) atTop (𝓝 0))
    {y : E} (hd : Tendsto (fun n => d (f n)) atTop (𝓝 y)) :
    y = 0 := by
  apply s.toTests.ext
  intro a
  rw [←inner_conj_symm,inner_zero_left]
  have ht := (tendsto_const_nhds (x:=s.J a)).inner (𝕜:=ℂ) hd
  rw [tendsto_nhds_unique ht (v.weak h hx hv a),map_zero]

end Variation
end Positions
#print axioms Positions.accepts_extension
#print axioms Positions.Variation.dual
#print axioms Positions.Variation.closable
end ADM.GraphKinematics
