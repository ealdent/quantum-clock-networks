import TorusOsgoodHeisenberg

/-! # From Schrödinger evolution and operator errors to integrated balance -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 480000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {h t δ ε : ℝ}

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  {v : ℝ → E} {K B R F G : ℝ → E →L[ℂ] E}

/-- A genuine solution on the observed interval. -/
structure Schrodinger (T h : ℝ) (K : ℝ → E →L[ℂ] E) (v : ℝ → E) : Prop where
  positive : 0 < h
  initial : ‖v 0‖ ≤ 1
  symmetric : ∀ t, |t| ≤ T → IsSelfAdjoint (K t)
  evolution : ∀ t, |t| ≤ T → HasDerivAt v ((-Complex.I/(h:ℂ)) • K t (v t)) t

theorem Schrodinger.norm_eq (p : Schrodinger T h K v) (ht : |t| ≤ T) :
    ‖v t‖ = ‖v 0‖ := by
  let I : E →L[ℂ] E := 1
  have deriv : ∀ s, |s| ≤ T → HasDerivAt (fun r => expect I (v r)) 0 s := by
    intro s hs
    have e := heisenberg (B:=fun _ => I) (R:=0) (p.symmetric s hs) (p.evolution s hs)
      (fun y => hasDerivAt_const s (I y)) (Eventually.of_forall (fun _ => le_rfl : ∀ _ : ℝ, ‖I‖ ≤ ‖I‖))
    have eq : bracket h (K s) I = 0 := by simp [bracket,I]
    rw [eq,zero_add] at e
    simpa only [expect,ContinuousLinearMap.zero_apply,inner_zero_right,Complex.zero_re] using e
  have hi : IntervalIntegrable (fun _ => (0:ℝ)) volume (-T) T := intervalIntegrable_const
  have z := derivative_balance hi hi deriv (ε:=0) (fun _ _ => by simp)
  have r : ‖v t‖ ^ 2 = ‖v 0‖ ^ 2 := by
    have hw : ∀ w : E, expect I w = ‖w‖^2 := by
      intro w
      unfold expect I
      rw [ContinuousLinearMap.one_apply,inner_self_eq_norm_sq_to_K]
      change ((‖w‖ : ℂ)^2).re = _
      rw [← Complex.ofReal_pow,Complex.ofReal_re]
    apply sub_eq_zero.mp
    simpa [hw] using z.2 t ht
  nlinarith [norm_nonneg (v 0),norm_nonneg (v t)]

theorem Schrodinger.norm_le (p : Schrodinger T h K v) (ht : |t| ≤ T) :
    ‖v t‖ ≤ 1 := (p.norm_eq ht).le.trans p.initial

def observable (v : ℝ → E) (F : ℝ → E →L[ℂ] E) (t : ℝ) : ℝ := expect (F t) (v t)

def velocity (h : ℝ) (K B R : ℝ → E →L[ℂ] E) (t : ℝ) := R t + bracket h (K t) (B t)

/-- B is the differentiable cylindrical test with strong derivative R.
F and G are the full test and full classical transport observable. -/
structure Estimate (T h δ ε : ℝ) (v : ℝ → E) (K F G B R : ℝ → E →L[ℂ] E) : Prop where
  target : IntervalIntegrable (observable v G) volume (-T) T
  actual : IntervalIntegrable (observable v (velocity h K B R)) volume (-T) T
  deriv : ∀ t, |t| ≤ T → ∀ y, HasDerivAt (fun s => B s y) (R t y) t
  bounded : ∀ t, |t| ≤ T → ∃ c : ℝ, ∀ᶠ s in 𝓝 t, ‖B s‖ ≤ c
  test : ∀ t, |t| ≤ T → ‖F t - B t‖ ≤ δ
  drift : ∀ t, |t| ≤ T → ‖velocity h K B R t - G t‖ ≤ ε

theorem operator_balance (p : Schrodinger T h K v) (e : Estimate T h δ ε v K F G B R) :
    Balance T (2*δ + ε*T) (observable v F) (observable v G) := by
  refine tested (W:=observable v B) e.target e.actual ?_
    (fun t ht => expect_le (p.norm_le ht) (e.test t ht))
    (fun t ht => expect_le (p.norm_le ht) (e.drift t ht))
  intro t ht
  obtain ⟨c,hc⟩ := e.bounded t ht
  exact heisenberg (p.symmetric t ht) (p.evolution t ht) (e.deriv t ht) hc

variable {ι κ : Type*} {L : Filter ι} {l : Filter κ} [NeBot l]
  {V : ι → ℝ → E} {A U J : ι → ℝ → E →L[ℂ] E}
  {a b c : κ → ℝ} {hbar : ι → ℝ}

theorem operator_limit (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0))
    (hh : Tendsto hbar L (𝓝 0))
    (hp : ∀ᶠ j in L, Schrodinger T (hbar j) (A j) (V j))
    (he : ∀ n, ∀ᶠ j in L, ∃ B R, Estimate T (hbar j) (a n) (b n + c n*hbar j)
      (V j) (A j) (U j) (J j) B R) :
    VanishingBalance L T (fun j => observable (V j) (U j)) (fun j => observable (V j) (J j)) := by
  apply remove_cutoff (l:=l) (e:=fun n => 2*a n + b n*T) (b:=c) _ hh
  · intro n
    filter_upwards [hp,he n] with j hj hnj
    obtain ⟨B,R,e⟩ := hnj
    exact (operator_balance hj e).weaken (le_of_eq (by ring))
  simpa using (ha.const_mul 2).add (hb.mul_const T)

#print axioms Schrodinger.norm_eq
#print axioms operator_balance
#print axioms operator_limit
end ADM.Quantum.Osgood
