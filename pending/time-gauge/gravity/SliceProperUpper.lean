import SliceProperMeter
import SliceConfidenceUpper

/-! # A finite shear instrument with fixed proper-time reports -/
noncomputable section
namespace ADM.Slice.Proper
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
open Quantum.Motion (Launch)
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Homogeneous (proper)
open Quantum.TorusAtlas.Homogeneous.Einstein (clockValue durations)
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1350000

variable {s c a p T ε t r : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}

open Resolve GroupLaw Hardy Mesh
variable {d e α δ : ℝ}

/-- Use exactly the shear POVM, with only its finite report table changed. -/
def meter (q : Launch u a j p T ε γ) (g : Grid T δ) : Detector (Fin g.n) Space :=
  relabel (encode u γ T) (Confidence.meter q g)

theorem meter_effect (q : Launch u a j p T ε γ) (g : Grid T δ) :
    (meter q g).effect = (Confidence.meter q g).effect := rfl

theorem meter_value (q : Launch u a j p T ε γ) (g : Grid T δ) (i : Fin g.n) :
    (meter q g).value i = clockValue u (γ (g.value i)) 0 - clockValue u (γ 0) 0 := by
  change encode u γ T (g.value i) = _
  rw [encode,Fiber.clipped_eq (g.bound i)]

theorem meter_proper (q : Launch u a j p T ε γ) (g : Grid T δ) (b : Gauge u) (i : Fin g.n) :
    (meter q g).value i = τ b γ (g.value i) :=
  encode_exact q b (g.bound i)

theorem transfer (q : Launch u a j p T ε γ) (g : Grid T δ) (b : Gauge u) {v : Space}
    (h : Confidence.Accurate (Confidence.meter q g) v T d e) :
    Records b γ Hardy.flow (meter q g) v T (fast c*d) e :=
  forward q b h

/-- For a given proper precision, choose the state before the launch and grid.
Only the shear measurement and its finite report table use the trajectory. -/
theorem uniform_prepare (hc : c ≠ 0) (hd : 0 < d) (hT : d ≤ fast c*(T/2))
    (hp : 0 < α) (he : 0 < e) (he' : e ≤ 1) :
    ∃ x : ↥(GroupLaw.domain Hardy.flow), ‖x.val‖ = 1 ∧
      (⟪x.val,energy Hardy.flow x⟫_ℂ).re = α + 2*fast c*Real.log (4/e)/d ∧
      ‖energy Hardy.flow x‖ ≤ α + 4*fast c*Real.log (4/e)/d ∧
      (∀ t : ℝ, Shift.Supported (Icc α (α + 4*fast c*Real.log (4/e)/d))
        (Gowdy.Weyl.fourier (embed (Hardy.flow t x.val)))) ∧
      ∀ {s a p ε : ℝ} {u : Atlas s c} {j : Fin 5} {γ : ℝ → Quantum.TorusAtlas.State}
        (q : Launch u a j p T ε γ) (g : Grid T ((d/fast c)/2)) (b : Gauge u),
        Records b γ Hardy.flow (meter q g) x.val T d e := by
  have hf := fast_pos hc
  have hh : d/fast c ≤ T/2 := (div_le_iff₀ hf).mpr (by rwa [mul_comm])
  obtain ⟨x,ξ,hx,_,hm,hb,hs⟩ := gauss_confidence hp he he' (half_pos (div_pos hd hf))
  have h₁ : Real.log (4/e)/(d/fast c/2) = 2*fast c*Real.log (4/e)/d := by
    rw [div_div_eq_mul_div,div_div_eq_mul_div]; ring
  have h₂ : 2*Real.log (4/e)/(d/fast c/2) = 4*fast c*Real.log (4/e)/d := by
    rw [div_div_eq_mul_div,div_div_eq_mul_div]; ring
  rw [h₁] at hm
  rw [h₂] at hb
  refine ⟨x,hx,hm,hb,fun t => by rw [← h₂]; exact (hs t).1,?_⟩
  intro s a p ε u j γ q g b
  have h := Confidence.meter_of_packet (α := Real.sqrt e) q g (by linarith only [hh]) hx
    (fun t => ⟨Shift.U t ξ,(hs t).2.1,(hs t).2.2.1⟩)
  rw [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num),Real.sq_sqrt he.le] at h
  have h' := transfer q g b h
  rwa [mul_div_cancel₀ _ hf.ne'] at h'

/-- A concrete uniform grid has at most one extra outcome beyond its
dimensionless length divided by the bin size. -/
theorem prepare (q : Launch u a j p T ε γ) (hd : 0 < d) (hT : d ≤ fast c*(T/2))
    (hp : 0 < α) (he : 0 < e) (he' : e ≤ 1) :
    ∃ (g : Grid T ((d/fast c)/2)) (x : ↥(GroupLaw.domain Hardy.flow)),
      g.n = ⌊4*fast c*T/d⌋₊ + 1 ∧ ‖x.val‖ = 1 ∧
      (⟪x.val,energy Hardy.flow x⟫_ℂ).re = α + 2*fast c*Real.log (4/e)/d ∧
      ‖energy Hardy.flow x‖ ≤ α + 4*fast c*Real.log (4/e)/d ∧
      (∀ t : ℝ, Shift.Supported (Icc α (α + 4*fast c*Real.log (4/e)/d))
        (Gowdy.Weyl.fourier (embed (Hardy.flow t x.val)))) ∧
      ∀ b : Gauge u, Records b γ Hardy.flow (meter q g) x.val T d e := by
  obtain ⟨x,hx,hm,hb,hs,h⟩ := uniform_prepare u.branch hd hT hp he he'
  let g := Mesh.uniform q.duration (half_pos (div_pos hd (fast_pos u.branch)))
  refine ⟨g,x,?_,hx,hm,hb,hs,h q g⟩
  have hsize : 2*T/(d/fast c/2) = 4*fast c*T/d := by
    rw [div_div_eq_mul_div,div_div_eq_mul_div]; ring
  rw [← hsize]
  rfl

#print axioms meter_value
#print axioms meter_proper
#print axioms transfer
#print axioms uniform_prepare
#print axioms prepare
end ADM.Slice.Proper
