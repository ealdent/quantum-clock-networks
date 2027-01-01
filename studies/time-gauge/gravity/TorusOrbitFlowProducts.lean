import TorusOrbitFlowOrder
import TorusOrbitFlowEnergy

/-! # Uniform finite products on packets and on the localized physical space -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open AntiWick.Infinite
variable {ι : Type}

theorem Propagates.reads (hp : Propagates T β ρ w F α ψ) :
    Reads T β ρ w α (fun h (_ : ι) => ψ h) := by
  intro B hc ε he
  filter_upwards [hp.2.2.2.1 B hc ε he,self_mem_nhdsWithin] with h hh hh' _ t ht
  let A := clockU (atPlanck β h) ρ w t
  change ‖A.symm ((B.dilate (atPlanck β h).unit).act (A (ψ h))) -
    (B.value (α t):ℂ) • ψ h‖ < ε
  rw [← A.norm_map,map_sub,map_smul,LinearIsometryEquiv.apply_symm_apply]
  have e : (atPlanck β h).unit = Real.sqrt h := by
    rw [atPlanck_pos β (show 0 < h from hh')]
    rfl
  rw [e]
  exact (le_abs_self _).trans_lt (hh t ht)

theorem Propagates.products (hp : Propagates T β ρ w F α ψ)
    (l : List (Query T ι)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ j,
      ‖(l.map (Query.op β ρ w h j)).prod (ψ h) -
        (l.map (Query.value α j)).prod • ψ h‖ < ε :=
  hp.reads.products l

def Query.first (e : Query T ι) : Query T (ι × UnitBall) where
  test := e.test
  cont := e.cont
  time := e.time ∘ Prod.fst
  bound j := e.bound j.1

theorem Selection.products (hp : Selection T β ρ w F α ψ) :
    ∃ ε : ℝ → ℝ, (∀ h, 0 < ε h) ∧ Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h => ‖gate F ε h (ψ h) - ψ h‖) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h => ‖gate F ε h‖) (𝓝[>] 0) (𝓝 1) ∧
      ∀ l : List (Query T ι), ∀ δ : ℝ, 0 < δ → ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ j,
        ‖((l.map (Query.op β ρ w h j)).prod -
          (l.map (Query.value α j)).prod • (1:End)) * gate F ε h‖ < δ := by
  obtain ⟨ε,he,hs,h₀,h₁,hb⟩ := hp
  refine ⟨ε,he,hs,h₀,h₁,fun l δ hd => ?_⟩
  have hr : Reads T β ρ w α (fun h (j : ι × UnitBall) => gate F ε h j.2.val) := by
    intro B hc r h
    filter_upwards [hb B hc r h] with k hk j t ht
    have e := (le_abs_self _).trans_lt (hk t ht)
    have hq := ((pull (atPlanck β k) ρ w t B - (B.value (α t):ℂ) • (1:End)) *
      gate F ε k).le_opNorm j.2.val
    exact hq.trans_lt ((mul_le_of_le_one_right (norm_nonneg _) j.2.property).trans_lt e)
  filter_upwards [hr.products (l.map Query.first) (δ/2) (half_pos hd)] with k hk j
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hd).le ?_)
    (half_lt_self hd)
  intro v hv
  specialize hk (j,⟨v,hv.le⟩)
  simp only [List.map_map] at hk
  exact hk.le

#print axioms Propagates.products
#print axioms Selection.products
end ADM.Quantum.Osgood
