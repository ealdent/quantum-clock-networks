import TorusPacketObservables

/-! # Translation invariance of the unrestricted neutral Husimi distribution -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


def spin (j : I) (t : ℝ) : Lp ℂ 2 (law AllMode) →ₗᵢ[ℂ] Lp ℂ 2 (law AllMode) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (law_turn (component j) t)

theorem spin_ae (j : I) (t : ℝ) (g : Lp ℂ 2 (law AllMode)) :
    ⇑(spin j t g) =ᵐ[law AllMode] g ∘ turn (component j) t :=
  Lp.coeFn_compMeasurePreserving g (law_turn (component j) t)

theorem spin_mode (j : I) (t : ℝ) (μ : AllOcc) (hμ : momentum μ = 0) :
    spin j t (mode μ) = mode μ := by
  have he : character (component j) t μ = 1 := by
    have h : (μ.map (component j)).sum = 0 := congrFun hμ j
    simp [character,h]
  apply Lp.ext
  filter_upwards [spin_ae j t (mode μ),mode_ae μ,
    (law_turn (component j) t).quasiMeasurePreserving.ae (mode_ae μ)] with y hs hc hr
  change mode μ (turn (component j) t y) = _ at hr
  rw [hs,Function.comp_apply,hr,hc,coeff_turn,he,one_mul]

theorem spin_neutral (j : I) (t : ℝ) (x : ↥neutral) :
    spin j t (analyze AllMode x.val) = analyze AllMode x.val := by
  refine ((spin j t).toContinuousLinearMap.hasSum (analyze_sum x.val)).unique ?_
  refine (analyze_sum x.val).congr_fun fun μ => ?_
  change spin j t (x.val μ • mode μ) = x.val μ • mode μ
  by_cases hμ : momentum μ = 0
  · rw [map_smul,spin_mode j t μ hμ]
  · rw [x.property μ hμ,zero_smul,map_zero]

theorem husimi_turn (j : I) (t : ℝ) (x : ↥neutral) (h : ℝ) (f : Labels → ℝ) :
    husimi x h (f ∘ turn (component j) t) = husimi x h f := by
  have he := spin_ae j t (analyze AllMode x.val)
  rw [spin_neutral] at he
  have ht := law_integral_turn (component j) t
    (fun y => (↑(f (Real.sqrt h • y) * ‖analyze AllMode x.val y‖^2) : ℂ))
  simp only [integral_complex_ofReal,Complex.ofReal_inj] at ht
  rw [husimi,husimi,← ht]
  apply integral_congr_ae
  filter_upwards [he] with y hy
  have e : turn (component j) t (Real.sqrt h • y) = Real.sqrt h • turn (component j) t y := by
    funext i
    simp only [Pi.smul_apply,turn,mul_smul_comm]
  rw [Function.comp_apply,e,hy,Function.comp_apply]

theorem turn_continuous (j : I) :
    Continuous (fun p : Labels × ℝ => turn (component j) p.2 p.1) := by
  apply continuous_pi
  intro i
  simp only [turn,Bargmann.phase]
  fun_prop

theorem turn_compose (j : I) (s t : ℝ) (y : Labels) :
    turn (component j) s (turn (component j) t y) = turn (component j) (s+t) y := by
  funext i
  simp only [turn,Bargmann.phase,add_mul,Complex.ofReal_add,Complex.exp_add,mul_assoc]

theorem turn_commute (j k : I) (s t : ℝ) (y : Labels) :
    turn (component j) s (turn (component k) t y) = turn (component k) t (turn (component j) s y) := by
  funext i
  simp only [turn,mul_left_comm]

theorem turn_period (j : I) (y : Labels) :
    Function.Periodic (fun t => turn (component j) t y) (2*π) := by
  intro t
  dsimp only
  rw [← turn_compose]
  suffices turn (component j) (2*π) y = y by rw [this]
  funext i
  have hi : ∃ n : ℤ, component j i = (n:ℝ) := by
    rcases i with i|⟨i,(_|_)⟩
    · exact ⟨0,by simp [component]⟩
    · exact ⟨-i.1.val j,by simp [component]⟩
    · exact ⟨i.1.val j,rfl⟩
  obtain ⟨n,hn⟩ := hi
  simp only [turn,Bargmann.phase,hn,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Complex.ofReal_intCast]
  rw [mul_comm (2 * (π:ℂ)),mul_assoc,Complex.exp_int_mul_two_pi_mul_I,one_mul]

#print axioms spin_neutral
#print axioms husimi_turn
#print axioms turn_period

end ADM.Quantum.AntiWick.Infinite.Packet
