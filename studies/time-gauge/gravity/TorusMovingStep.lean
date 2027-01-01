import TorusMovingStable

/-! # Moving the center at fixed displacement, including the indefinite kinetic form -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Gauge Ball Coord frame)
open TorusLapse (Cap)
open TorusStaticKin (lap hess correction reduce)
open Real (exp sqrt)
variable {s c a ε η δ C K : ℝ} {u : Atlas s c} {d z d' z' : Input}
  {X P B F : Tensor R} {f : R}

open Strong (strength_nn displacement_le h1_le)

def travel (d z d' z' : Input) := ‖d'-d‖ + ‖z'-z‖

theorem travel_nn (d z d' z' : Input) : 0 ≤ travel d z d' z' :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem step_data (b : Gauge u) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ p in 𝓝 (diagonal s,diagonal s),
      let d := p.1.1
      let z := p.1.2
      let d' := p.2.1
      let z' := p.2.2
      d.1 = z.1 → d'.1 = z'.1 → d-z = d'-z' →
      Stable b d z K ∧ Stable b d' z' K ∧
      M (momentum u d' z' - momentum u d z) +
        W (divT chart (momentum u d' z' - momentum u d z)) ≤
        K * travel d z d' z' * strength d z := by
  obtain ⟨A,hA,h₁⟩ := stable_near b
  obtain ⟨B,_,h₂⟩ := strong_secant u
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  filter_upwards [h₁.prod_nhds h₁,h₂] with p hp hq
  dsimp only
  intro hr ht he
  refine ⟨(hp.1 hr).enlarge (le_max_left _ _),(hp.2 ht).enlarge (le_max_left _ _),?_⟩
  have hx := congrArg (fun v : Input => frame v.2.1) he
  have hv := congrArg (fun v : Input => frame v.2.2) he
  exact (hq hr ht hx hv).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right A B) (travel_nn _ _ _ _)) (strength_nn _ _))

theorem kinetic_local (b : Gauge u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (diagonal s,diagonal s),
      let d := p.1.1
      let z := p.1.2
      let d' := p.2.1
      let z' := p.2.2
      d.1 = z.1 → d'.1 = z'.1 → d-z = d'-z' →
      |Kinetic b d' z' - Kinetic b d z| ≤
        C * travel d z d' z' * strength d z *
          (sqrt (energy u d z) + travel d z d' z' * strength d z) := by
  obtain ⟨K,hK,h⟩ := step_data b
  obtain ⟨C,hC,hc⟩ := kinetic_diff b (show 1 ≤ 36*K by linarith only [hK])
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hc] with p hp hq
  dsimp only
  intro hr ht he
  obtain ⟨hd,_,hb⟩ := hp hr ht he
  let δ := travel p.1.1 p.1.2 p.2.1 p.2.2
  let Y := strength p.1.1 p.1.2
  let y := sqrt (energy u p.1.1 p.1.2)
  have hδ : 0 ≤ δ := travel_nn _ _ _ _
  have hY : 0 ≤ Y := strength_nn _ _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hk := zero_lt_one.trans_le hK
  have hc₁ : K ≤ 36*K := by linarith only [hK]
  let F := fun η : ℝ => C * δ * (Y + η) * ((y + η) + δ * (Y + η))
  suffices ∀ η : ℝ, 0 < η →
      |Kinetic b p.2.1 p.2.2 - Kinetic b p.1.1 p.1.2| ≤ F η by
    simpa only [F,add_zero] using absorb_zero_limit (F:=F) (by unfold F; fun_prop) this
  intro η hη
  have h₁ : K * Y ≤ 36*K * (Y+η) :=
    mul_le_mul hc₁ (le_add_of_nonneg_right hη.le) hY (by positivity)
  have h₂ : K * δ * Y ≤ 36*K * δ * (Y+η) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hc₁ hδ) (le_add_of_nonneg_right hη.le)
      hY (by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hc₁ (add_nonneg hy hη.le)
  obtain ⟨f,hf,hu,hw⟩ := hd.choose hK hη
  exact hq f (Y+η) (y+η) (by positivity) (by positivity)
    (hd.strong.trans h₁) hf (hd.div.trans h₁)
    ((le_add_of_nonneg_right (W_nonneg _)).trans (hb.trans h₂))
    ((le_add_of_nonneg_left (M_nonneg _)).trans (hb.trans h₂))
    (hu.trans h₃) (hw.trans h₃)

#print axioms travel_nn
#print axioms step_data
#print axioms kinetic_local

end ADM.Quantum.Motion.Moving
