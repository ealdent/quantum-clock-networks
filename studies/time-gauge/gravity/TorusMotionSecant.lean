import TorusMotionFiber

/-! # A first difference at fixed waves, uniform up to zero energy -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Ball Coord frame)
open TorusAtlas.Clip (Window)
open TorusModuli (Hom)
open TorusStaticKin (lap hess correction reduce)
open Real (exp sqrt)
variable {s c a : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {z : Q}
  {f g₀ : R} {X A B : Tensor R} {V : Vec R}
open TorusAtlas.Local (JointAt)
open TorusAtlas (weaken)
open TorusLapse (Cap)
variable {ε : ℝ} {F : Input → R}

private theorem split_bound {w w' p p' q q' A B C D m y δ : ℝ}
    (hw : |w'| ≤ A) (hΔ : |w'-w| ≤ A * δ)
    (hp : |p| ≤ B*y*m) (hp' : |p'-p| ≤ B*δ*m*(y+δ*m))
    (hq : |q| ≤ C*y*m) (hq' : |q'-q| ≤ D*δ*m*(y+δ*m))
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hδ : 0 ≤ δ) :
    |w'*(p'+q') - w*(p+q)| ≤ A*(2*B+C+D)*δ*m*(y+δ*m) := by
  have h₁ := mul_le_mul hw ((abs_add_le _ _).trans (add_le_add hp' hq'))
    (abs_nonneg _) ha
  have h₂ := mul_le_mul hΔ ((abs_add_le _ _).trans (add_le_add hp hq))
    (abs_nonneg _) (mul_nonneg ha hδ)
  rw [show w'*(p'+q') - w*(p+q) =
    w'*((p'-p)+(q'-q)) + (w'-w)*(p+q) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add h₁ h₂).trans ?_
  linarith only [show 0 ≤ A*(B+C)*δ^2*m^2 by positivity]

theorem secant (u : Atlas s c) : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ p in 𝓝 (center s,center s), waveQ p.1 = waveQ p.2 → freeP p.1 = freeP p.2 →
      |excess u p.1 - excess u p.2| ≤ C * ‖p.1 - p.2‖ * waveSize p.2 *
        (sqrt (excess u p.2) + ‖p.1 - p.2‖ * waveSize p.2) := by
  obtain ⟨K,h⟩ := fiber u
  have hk := zero_lt_one.trans_le h.unit
  obtain ⟨A,ha,hw,hΔ⟩ := weight_bounds u
  obtain ⟨B,hb,hp,hp'⟩ := kinetic h.unit h.absorbed h.solved h.change
  obtain ⟨D,hd,hq'⟩ := h.lower_change
  refine ⟨A*(2*B+(2+K)*K+D),by positivity,?_⟩
  filter_upwards [u.near.prod_nhds u.near,hw.prod_nhds hp, h.lower_cost.prod_nhds h.lower_cost,
    hΔ,hp',hq'] with p hu h₁ h₂ h₃ h₄ h₅ hx hv
  have he := split_bound h₁.1 h₃ h₁.2 (h₄ hx hv) h₂.2 (h₅ hx hv) ha.le hb.le
    (by positivity) (norm_nonneg _)
  rwa [← balance hu.1, ← balance hu.2] at he

#print axioms secant

end ADM.Quantum.Motion
