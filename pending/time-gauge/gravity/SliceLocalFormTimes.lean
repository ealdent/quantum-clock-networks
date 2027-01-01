import SliceLocalFormMatch

/-! # A countable exception set for the pointwise resolution budget -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace LocalForm
open scoped InnerProduct Real
open ContinuousLinearMap Pair LocalAction.Torus
variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {J : E →ₗᵢ[ℂ] F} {T : X → (F →ₗᵢ[ℂ] F)}
open Reduction TopologicalSpace
variable {S : Set ℝ} {r : ℝ} {U : Set E}
variable {u v : E} {w : X → F} {b : F} {L d c ε η K : ℝ}
variable {G : ℝ → Op E} {W : ℝ → ℝ → X → E → F}

/-- Resolution follows the positive time separation. Both errors are measured
on one physical input. Each starting time and each input may have its own
range of validity. This imposes no condition on equal-time products. -/
def LocalOn (J : E →ₗᵢ[ℂ] F) (T : X → (F →ₗᵢ[ℂ] F)) (G : ℝ → Op E)
    (W : ℝ → ℝ → X → E → F) (L ε η : ℝ) (S : Set ℝ) (v : E) : Prop :=
  ∀ r ∈ S, ∀ᶠ t : ℝ in 𝓝[≠] r, t ∈ S →
    Match J T (fun x => W r |t-r| x v) (W t |t-r| 0 v) (G r v) (G t v) L |t-r| ε η

/-- The positive-resolution norm has a pointwise asymptotic budget at t. -/
def Budget (W : ℝ → ℝ → X → E → F) (K : ℝ) (v : E) (t : ℝ) : Prop :=
  ∀ᶠ d : ℝ in 𝓝[>] 0, d * ‖W t d 0 v‖ ≤ K

def sensitive (G : ℝ → Op E) (c : ℝ) (v : E) (r : ℝ) : Prop :=
  ∀ᶠ t : ℝ in 𝓝[≠] r, c * |t-r| < ‖⟪G r v,G t v⟫_ℂ - ⟪G t v,G r v⟫_ℂ‖

theorem LocalOn.scarce (hl : LocalOn J T G W L ε η S v) (q : Fixed J T)
    (hL : 0 < L) (hε : 0 ≤ ε) (hk : 2*(4*π*L)^3*K^2 + ε + η ≤ c) :
    {r ∈ S | sensitive G c v r ∧ Budget W K v r}.Countable := by
  apply LocalForm.scarce (K:=K) (u:=fun r d => |d| * ‖W r d 0 v‖) (by intros; positivity)
  · intro r hr
    have hb : ∀ᶠ t : ℝ in 𝓝[≠] r, L*|t-r| < 1/(4*π) := by
      have hc : ContinuousAt (fun t : ℝ => L * |t-r|) r := by fun_prop
      exact (hc.eventually (gt_mem_nhds (show L*|r-r| < 1/(4*π) by
        rw [sub_self,abs_zero,mul_zero]; positivity))).filter_mono nhdsWithin_le_nhds
    filter_upwards [hl r hr.1,hr.2.1,hb,self_mem_nhdsWithin] with t ht hs hd hne ht'
    simpa only [abs_abs] using (ht ht'.1).price q hL
      (abs_pos.mpr (sub_ne_zero.mpr (show t ≠ r from hne))) hd.le hε hs hk
  intro r hr
  filter_upwards [hr.2.2,self_mem_nhdsWithin] with d hd hd'
  simpa only [abs_of_pos (show 0 < d from hd')] using hd
#print axioms LocalOn.scarce

end LocalForm

end ADM.Slice
