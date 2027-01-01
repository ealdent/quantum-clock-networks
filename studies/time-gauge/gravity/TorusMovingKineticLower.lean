import TorusMovingKineticFlux

/-! # The weighted kinetic energy modulo the longitudinal correction -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set TorusSpace Wheeler
open scoped Topology ContDiff
open TorusAtlas (Atlas Gauge Ball)
open TorusAtlas.Local (JointAt)
open TorusStaticKin (hess reduce)
open TorusLapse (Cap)
open LatticeLift (kin)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

variable {s c ε η δ C K : ℝ} {u : Atlas s c}

namespace Kinetic

variable {z : Q} {a : R}

/-- No bound on the Hessian of the correcting potential is needed. -/
theorem Jets.error (h : Jets z a η) (hη : η ≤ 1) (B : Tensor R) (f : R) :
    let U := reduce (g z).b B f
    let w := W (grad chart f)
    |avg (a * kin (g z).q B B) - avg (a * kin (g z).q U U)| ≤
      2*W ((g z).divP B)*w + 1953*η*M U*w + 1228800*η*w^2 := by
  intro U w
  have hη' := hη.trans (by norm_num : (1:ℝ) ≤ 2)
  have h₁ := (W_cs (a • (g z).divP B) (grad chart f)).trans
    (mul_le_mul_of_nonneg_right (W_mul h.abs _) (W_nonneg _))
  have h₂ := (W_cs (defect z a U) (grad chart f)).trans
    (mul_le_mul_of_nonneg_right (h.defect_bound hη' U) (W_nonneg _))
  have h₃ := div_weight_D_test hη h.inv h.db h.ddb h.abs h.da h.dda f
  have h₄ := divP_D_weight_test hη h.inv h.db h.ddb h.dq h.ddq h.abs
    (fun x k => (h.da x k).trans hη') f
  rw [decompose z a B f]
  dsimp only [w,U] at *
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).1,(abs_le.mp h₃).1,(abs_le.mp h₄).2]
  · linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).2,(abs_le.mp h₃).2,(abs_le.mp h₄).1]

private theorem price {r m w d : ℝ} (hn : 0 ≤ η) (hc : 1230755*η ≤ ε)
    (hm : m ≤ r) (hw : w ≤ r) (hw₀ : 0 ≤ w) (hd : d ≤ η*r) :
    2*d*w + 1953*η*m*w + 1228800*η*w^2 ≤ ε*r^2 := by
  have hr := hw₀.trans hw
  have h₁ := mul_le_mul hd hw hw₀ (mul_nonneg hn hr)
  have h₂ := mul_le_mul hm hw hw₀ hr
  have h₃ := pow_le_pow_left₀ hw₀ hw 2
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hn,mul_le_mul_of_nonneg_left h₃ hn,
    mul_le_mul_of_nonneg_right hc (sq_nonneg r)]

theorem Jets.lower (h : Jets z a η) (hn : 0 ≤ η) (hη : η ≤ 1) (hc : 1230755*η ≤ ε)
    (B : Tensor R) (f : R) {X : Tensor R}
    (hd : W ((g z).divP B) ≤ η*(H1 X + M (reduce (g z).b B f) + W (grad chart f))) :
    let U := reduce (g z).b B f
    let r := H1 X + M U + W (grad chart f)
    M U^2/8 - L (pair (g z).q U)^2 - ε*r^2 ≤ avg (a * kin (g z).q B B) := by
  intro U r
  have hm : 0 ≤ M U := M_nonneg U
  have hw := W_nonneg (grad chart f)
  have hg : 0 ≤ H1 X := add_nonneg (M_nonneg _) (G_nonneg _)
  have he := (h.error hη B f).trans (price hn hc
    (show M U ≤ r from by unfold r; linarith only [hw,hg])
    (show W (grad chart f) ≤ r from by unfold r; linarith only [hm,hg]) hw hd)
  exact (sub_le_iff_le_add.mpr ((weighted_metric h.q h.weight U).1.trans
    (by linarith only [(abs_le.mp he).1])))

end Kinetic

theorem kinetic_lower (b : Gauge u) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ p in 𝓝 (diagonal s), ∀ f : R,
      let B := momentum u p.1 p.2
      let U := reduce (g (u.core p.2)).b B f
      let r := H1 (displacement p.1 p.2) + M U + W (grad chart f)
      W ((g (u.core p.2)).divP B) ≤ η*r →
        M U^2/8 - L (pair (g (u.core p.2)).q U)^2 - ε*r^2 ≤ Kinetic b p.1 p.2 := by
  let η := min 1 (ε/1230755)
  have hn : 0 < η := by unfold η; positivity
  refine ⟨η,hn,?_⟩
  filter_upwards [(continuous_snd.tendsto (diagonal s)).eventually
    (Kinetic.near b hn)] with p hp f B U r hd
  exact hp.lower hn.le (min_le_left _ _) (by
    linarith only [show η ≤ ε/1230755 from min_le_right _ _]) B f
      (X:=displacement p.1 p.2) hd

#print axioms Kinetic.Jets.error
#print axioms Kinetic.Jets.lower
#print axioms kinetic_lower
end ADM.Quantum.Motion.Moving
