import SplitEscapeTests

/-! # An approximate eigenvector imposes the Hermite recurrence on all pairings -/
noncomputable section
namespace ADM.Split.Escape
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitWick.Grid SplitWick.Recovery
open scoped InnerProductSpace ComplexConjugate
variable {β κ : Type} {B : ℕ → Op β κ} {V : ℝ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Poly β κ → H} {x y : ℕ → H} {z : ℕ → ℂ} {a Z : ℂ}

theorem graph_next (hg : Graph J B x y)
    (hr : Tendsto (fun j => y j - z j • x j) atTop (𝓝 0))
    (hz : Tendsto z atTop (𝓝 Z))
    (u : ℕ → Poly β κ) (hu : ∃ C : ℝ, ∀ᶠ j in atTop, ‖J (u j)‖ ≤ C)
    (ha : Tendsto (fun j => ⟪J (u j),x j⟫_ℂ) atTop (𝓝 a)) :
    Tendsto (fun j => ⟪J (B j (u j)),x j⟫_ℂ) atTop (𝓝 (Z*a)) := by
  obtain ⟨C,hC⟩ := hu
  have he : Tendsto (fun j => ⟪J (u j),y j - z j • x j⟫_ℂ) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (g:=fun j => C * ‖y j - z j • x j‖) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [hC] with j hj
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hj (norm_nonneg _))
    · simpa only [norm_zero,mul_zero] using hr.norm.const_mul C
  unfold Graph at hg
  simp only [inner_sub_right,inner_smul_right,hg] at he
  simpa only [sub_add_cancel,zero_add] using he.add (hz.mul ha)

theorem graph_rung (hJ : Realizes J) (h : GaussianMoments B V)
    (hs : Energy.Symmetric B) (hg : Graph J B x y)
    (hr : Tendsto (fun j => y j - z j • x j) atTop (𝓝 0))
    (hz : Tendsto z atTop (𝓝 Z))
    (u : Poly β κ) (ha : Tendsto (fun j => ⟪J u,x j⟫_ℂ) atTop (𝓝 a)) (k : ℕ) :
    Tendsto (fun j => ⟪J (rung (B j) V u k),x j⟫_ℂ) atTop (𝓝 (Hermite.P Z V k * a)) := by
  induction k using Nat.twoStepInduction with
  | zero => simpa only [rung,Hermite.P,one_mul] using ha
  | one =>
    exact graph_next hg hr hz (fun _ => u) (bounded_rung hJ h hs u 0) ha
  | more k ih ih' =>
    have hv := graph_next hg hr hz _ (bounded_rung hJ h hs u (k+1)) ih'
    have ht := hv.sub (ih.const_mul (coeff V k))
    simp only [rung,test_sub hJ,hJ.scale_test,real_coeff]
    simpa only [Hermite.P,sub_mul,mul_assoc,coeff] using ht

#print axioms graph_next
#print axioms graph_rung

end ADM.Split.Escape
