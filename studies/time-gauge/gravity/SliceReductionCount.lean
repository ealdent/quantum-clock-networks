import SliceReductionGap

/-! # A finite bound on the number of exact calibration times -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Reduction
open scoped InnerProduct Real
open ContinuousLinearMap Pair LocalAction.Torus
variable {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {J : E →ₗᵢ[ℂ] F} {T : X → (F →ₗᵢ[ℂ] F)}
variable {G : ℝ → X → Op E} {c D k M N r t d : ℝ}
  {A : X → Op F} {B : Op F} {x y : X}
variable {P : ℝ → X → Op F} {b : ℝ}

theorem same_bin {d D r t : ℝ} (hd : 0 < d) (hr : |r| ≤ D) (ht : |t| ≤ D)
    (he : ⌊(r+D)/d⌋₊ = ⌊(t+D)/d⌋₊) : |t-r| < d := by
  have lo (u : ℝ) (hu : |u| ≤ D) := (le_div_iff₀ hd).mp
    (Nat.floor_le (div_nonneg (show 0 ≤ u+D by linarith [(abs_le.mp hu).1]) hd.le))
  have up (u : ℝ) := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one ((u+D)/d))
  have h1 := lo r hr
  have h2 := up r
  rw [he] at h1 h2
  exact abs_lt.mpr ⟨by linarith [lo t ht],by linarith [up t]⟩

/-- One exact site per time suffices. It can depend on the time. -/
def accurate (G : ℝ → X → Op E) (J : E →ₗᵢ[ℂ] F)
    (P : ℝ → X → Op F) (D b k : ℝ) : Set ℝ :=
  {t | |t| ≤ D ∧ |t-b| < k ∧ ∃ x, compress J (P t x) = G t x}

theorem Response.capacity (g : Response G c D) (q : Fixed J T)
    (m : ∀ r, r ∈ accurate G J P D b k → Moves J T (P r))
    (hp : Events.Local P b k M) :
    Nonempty (↥(accurate G J P D b k) ↪ Fin (⌊2*D/gap c k M⌋₊+1)) := by
  have hd := gap_pos g.pos hp.speed hp.size
  refine ⟨⟨fun r => ⟨⌊(r.val+D)/gap c k M⌋₊,Nat.lt_succ_of_le ?_⟩,?_⟩⟩
  · exact Nat.floor_mono (div_le_div_of_nonneg_right
      (by linarith [(abs_le.mp r.property.1).2]) hd.le)
  intro r t he
  have hlt := same_bin hd r.property.1 t.property.1 (congrArg Fin.val he)
  apply Subtype.ext
  by_contra hne
  obtain ⟨x,hx⟩ := r.property.2.2
  obtain ⟨y,hy⟩ := t.property.2.2
  exact hlt.not_ge (g.gap_le r.property.1 t.property.1 q (m _ r.property)
    hp r.property.2.1 t.property.2.1 hx hy hne)
#print axioms same_bin
#print axioms Response.capacity

end Reduction

end ADM.Slice
