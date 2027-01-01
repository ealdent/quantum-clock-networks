import TorusMovingDivLip

/-! # Divergence control under finite changes of both comparison points

The Lipschitz constant works for every requested coefficient of the momentum
increment. Only the neighborhood shrinks. Neither endpoint has to be neutral.
-/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter TorusSpace Wheeler
open scoped Topology
open TorusStaticKin (reduce)
open TorusLapse (Cap)
open TorusAtlas (Atlas Ball)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1150000

variable {s c ε m n : ℝ} {u : Atlas s c} {d z d' z' : Input}
  {A B P X Y : Tensor R} {v : Vec R} {f : R}

/-- The small multiple of the change in momentum is separated from the fixed
Lipschitz cost of moving the coefficients. -/
theorem div_secant (u : Atlas s c) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ p in 𝓝 ((center s,center s),(center s,center s)),
      let d := p.1.1
      let z := p.1.2
      let d' := p.2.1
      let z' := p.2.2
      let X := displacement d z
      let B := momentum u d z
      let B' := momentum u d' z'
      displacement d' z' = X →
        W (divT chart (B' - B)) ≤ ε * M (B' - B) +
          C * (‖d'-d‖+‖z'-z‖) * (H1 X + M B) := by
  obtain ⟨K,hK,hL⟩ := Div.uniform_lip u
  refine ⟨2187/2*K,by positivity,?_⟩
  intro ε he
  have h₁ : Tendsto (fun p : (Input × Input) × (Input × Input) => (p.2.1,p.1.1))
      (𝓝 ((center s,center s),(center s,center s))) (𝓝 (center s,center s)) :=
    (continuous_snd.fst.prodMk continuous_fst.fst).tendsto _
  have h₂ : Tendsto (fun p : (Input × Input) × (Input × Input) => (p.2.2,p.1.2))
      (𝓝 ((center s,center s),(center s,center s))) (𝓝 (center s,center s)) :=
    (continuous_snd.snd.prodMk continuous_fst.snd).tendsto _
  have h₃ := (u.near.and (Div.P_first u one_pos)).prod_nhds (u.near.and (Div.q_first u one_pos))
  have h₄ := u.near.prod_nhds (u.near.and ((Div.q_first u (show 0 < ε/729 by positivity)).and
    (q_small u (show (0:ℝ) < 1/256000 by norm_num))))
  filter_upwards [h₁.eventually hL,h₂.eventually hL,h₃.prod_nhds h₄] with p hp hq h
  dsimp only
  intro hX
  have e₁ : K*‖p.2.1-p.1.1‖ ≤ K*(‖p.2.1-p.1.1‖+‖p.2.2-p.1.2‖) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hK.le
  have e₂ : K*‖p.2.2-p.1.2‖ ≤ K*(‖p.2.1-p.1.1‖+‖p.2.2-p.1.2‖) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hK.le
  exact (Div.secant_estimate h.1.1.1 h.1.2.1 h.2.1 h.2.2.1 h.1.1.2 h.1.2.2
    (hp.1.weaken e₁) (hq.2.1.weaken e₂) (fun x => (hq.2.2 x).le e₂)
    (Div.inverse_cap h.2.2.2.2) h.2.2.2.1 hX).trans_eq (by ring)

#print axioms div_secant

end ADM.Quantum.Motion.Moving
