import GowdyArealReductionFlow
import GowdyArealCurveSmooth

/-! # Actual vacuum velocities and the sole null direction -/
noncomputable section
namespace ADM.Gowdy.ArealReduction
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open MeasureTheory Real
open scoped Interval Topology
open ArealCanonical (Q P E boundary)
open ArealForm (u)

open Cauchy
variable {d : Data} {s c L ε : ℝ} {φ γ : Field}

variable {R : ℝ}

open Set
variable {x y : Chart} {ψ η : Field} {S T : ℝ}

open ArealCharge ArealCurve
open scoped ContDiff

/-- Velocities of exact constrained data, including the two finite variables. -/
def Velocity (x v : Chart) : Prop :=
  ∃ g : ℝ → Chart, g 0 = x ∧ (∀ᶠ t in 𝓝 0, Shell (g t)) ∧
    HasDerivAt (fun t => (g t).ell) v.ell 0 ∧
    HasDerivAt (fun t => (g t).piL) v.piL 0 ∧
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => (g z.1).data.g z.2) ∧
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => (g z.1).data.p z.2) ∧
    ∀ y, HasDerivAt (fun t => (g t).data.g y) (v.data.g y) 0 ∧
      HasDerivAt (fun t => (g t).data.p y) (v.data.p y) 0

theorem velocity_iff (x v : Chart) : Velocity x v ↔ SmoothVelocity x.data v.data := by
  constructor
  · rintro ⟨g,h₀,hz,_,_,hg,hp,h⟩
    exact ⟨fun t => (g t).data,congrArg Chart.data h₀,hz,hg,hp,h⟩
  rintro ⟨g,h₀,hz,hg,hp,h⟩
  exact ⟨fun t => ⟨x.ell+t*v.ell,x.piL+t*v.piL,g t⟩,by simp [h₀],hz,
    by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const v.ell).const_add x.ell,
    by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const v.piL).const_add x.piL,
    hg,hp,h⟩

theorem cone (x v : Chart) (hd : Smooth x.data) (hz : Shell x) :
    Velocity x v ↔ Tangent x.data v.data ∧ (generator x.data hd = zero → v.data.momentum = 0) :=
  (velocity_iff x v).trans (smoothVelocity_iff hd hz.2)

private theorem split_dir (w : Chart) (hw : Smooth w.data) :
    ∃ b c : Chart, Smooth b.data ∧ Smooth c.data ∧ b.data.momentum = 0 ∧
      c.data.momentum = 0 ∧ ∀ v, Chart.pair v w = Chart.pair v b + Chart.pair v c := by
  let p : Data := ⟨w.data.g,fun _ => 0,w.data.g2,contDiff_const⟩
  let q : Data := ⟨fun _ => 0,w.data.p,contDiff_const,w.data.p1⟩
  refine ⟨⟨w.ell,w.piL,p⟩,⟨0,0,q⟩,⟨⟨hw.circle.1,fun _ => rfl⟩,hw.g,contDiff_const⟩,
    ⟨⟨fun _ => rfl,hw.circle.2⟩,contDiff_const,hw.p⟩,
    by simp [Data.momentum,p],by simp [Data.momentum,q],?_⟩
  intro v
  have h := omega_line_right p q v.data 1
  have e : line p q 1 = w.data := Data.ext (fun _ => by simp [line,p,q])
    (fun _ => by simp [line,p,q])
  rw [e,one_mul] at h
  simp [Chart.pair,h,add_assoc]

/-- Testing against actual velocities gives the same null space, including
at the singular stratum where velocities do not form a vector space. -/
theorem physical_null (x v : Chart) (hd : Smooth x.data) (hz : Shell x) :
    (Velocity x v ∧ ∀ w, Velocity x w → Chart.pair v w = 0) ↔
      v.ell = 0 ∧ v.piL = 0 ∧ ∃ b : ℝ, v.data = scale b (generator x.data hd) := by
  rw [← Chart.null_iff x v hd]
  constructor
  · rintro ⟨hv,h⟩
    refine ⟨((cone x v hd hz).mp hv).1,?_⟩
    intro w hw
    by_cases hs : generator x.data hd = zero
    · obtain ⟨b,c,hb,hc,h₁,h₂,he⟩ := split_dir w hw.1
      have kb := (cone x b hd hz).mpr ⟨(stationary hd hs b.data).1.mpr hb, fun _ => h₁⟩
      have kc := (cone x c hd hz).mpr ⟨(stationary hd hs c.data).1.mpr hc, fun _ => h₂⟩
      rw [he,h b kb,h c kc,add_zero]
    exact h w ((cone x w hd hz).mpr ⟨hw,fun e => (hs e).elim⟩)
  intro h
  refine ⟨(cone x v hd hz).mpr ⟨h.1,?_⟩,fun w hw => h.2 w ((cone x w hd hz).mp hw).1⟩
  intro e
  obtain ⟨b,hb⟩ := ((Chart.null_iff x v hd).mp h).2.2
  simp [hb,e,Data.momentum,scale,zero]

#print axioms velocity_iff
#print axioms cone
#print axioms physical_null

end ADM.Gowdy.ArealReduction
