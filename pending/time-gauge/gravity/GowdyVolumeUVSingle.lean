import GowdyVolumeUVSingleTurn

/-! # One fixed excited state gives an upward change flanked by two downward changes -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)
open VolumeUVZeno (compressed factor Step Locality project_inner)
open VolumeUVCdf (cdf_shift cdf_top cdf_bot)
open Product (site)
open ArealFree (lift)

variable {U : ℝ → ℝ → Op State} {L : ℝ → ℝ → ℂ} {A K : ℝ} {f : Weyl.H}
open Set
variable {B C c l u d : ℝ}

def record (U : ℝ → ℝ → Op State) (f : Weyl.H) (A c : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  cdf (U A t (tensor f (excite n Ω))) c

theorem Realizes.launch (hU : Realizes U L) (f : Weyl.H) (A c : ℝ) (n : ℕ) :
    record U f A c n A = cdf (tensor f Ω) c := by
  rw [record,hU.implements.propagates.self,excited_input]

theorem Realizes.turns (hU : Realizes U L) (hL : FiniteRate L A f)
    (hf : ‖f‖ = 1) (hs : ∀ᵐ k : ℝ, K < |k| → f k = 0)
    (hd : 0 < d) (hd' : ∀ᵐ k : ℝ, |k| < d → f k = 0)
    (hp : 0 < ‖Weyl.integralF f c‖^2) (h0 : 0 < cdf (tensor f Ω) c)
    (h1 : cdf (tensor f Ω) c < 1) (hl : B < A) (hr : A < C) :
    ∀ᶠ n in atTop, Turns (record U f A c n) B A C := by
  have hb := hU.implements.high_retreat hl f c
  rw [hf,one_pow] at hb
  filter_upwards [hb.eventually (lt_mem_nhds h1),
    (hU.implements.high_escape hr f c).eventually (gt_mem_nhds h0)] with n hn hm
  apply turns_of_rate hl hr
  · rwa [hU.launch]
  · rwa [hU.launch]
  · simp only [hU.launch]
    exact log_infinite (F := fun h => record U f A c n (A+h) - cdf (tensor f Ω) c)
      (mul_pos hp (logCoeff_pos A)) (hU.fixed_pair_rate hL hf hs hd hd' n c)

theorem continuous_record {r : ℝ → ℝ} (hr : Continuous r)
    (f : Weyl.H) (A c : ℝ) (n : ℕ) : Continuous (record (flow r) f A c n) := by
  let x : State := tensor f (excite n Ω)
  have ht : Continuous (fun t : ℝ => (A,t,x)) := by fun_prop
  have he := (history hr).joint.comp ht
  change Continuous (fun t : ℝ => (history hr).U A t x) at he
  simp only [history_apply] at he
  have hz := (VolumeUVCdf.cdf_joint (E := Radiation)).comp
    (he.prodMk (continuous_const (y := c)))
  exact hz

theorem triple_reading (hlu : l < u) (c : ℝ) :
    ∃ f : Weyl.H, ‖f‖ = 1 ∧ (∀ᵐ k : ℝ, k ∉ Icc l u → f k = 0) ∧
      ∀ (s : ℝ) {B A C : ℝ}, B < A → A < C → ∀ᶠ n in atTop,
        ‖tensor f (excite n Ω)‖ = 1 ∧
        Turns (record (flow (fun t => s*t)) f A c n) B A C ∧
        Triple (record (flow (fun t => s*t)) f A c n) B A C := by
  obtain ⟨f,d,hf,hs,hd,hd',hp,h0,h1⟩ := prepared_band hlu c
  refine ⟨f,hf,hs,?_⟩
  intro s B A C hl hr
  have he := (realizes_flow (fun t => s*t)).turns (affine_rate (on_band hs) s A)
    hf (on_band hs) hd hd' hp h0 h1 hl hr
  filter_upwards [he] with n hn
  refine ⟨?_,hn,hn.triple (continuous_record (by fun_prop) _ _ _ _)⟩
  rw [tensor_norm,excite_norm,hf,one_mul]

#print axioms record
#print axioms Realizes.launch
#print axioms Realizes.turns
#print axioms continuous_record
#print axioms triple_reading

end ADM.Gowdy.VolumeUV
