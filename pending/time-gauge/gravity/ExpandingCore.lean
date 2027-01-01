import ExpandingEndpoint

/-! # No nonvacuum exact normal solution on the joint polynomial core -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

open Filter
open scoped Topology InnerProductSpace
open HalfFock (P embed Space)
open HalfFock.Oscillator.Profile (Positive Solution)

variable {m c : ℝ} {v : Wave} {F : R → P}
theorem Cylinder.endpoint (h : Cylinder m v F) (σ : R) :
    Endpoint (fun s => embed (F s)) σ (-1) := by
  have g := h.continuous 0 σ
  have b : Tendsto (fun t : ℝ => Real.exp (-1*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1:ℝ)<0))
  intro p
  have e := tendsto_const_nhds (x := embed p) |>.inner (𝕜 := ℂ) (g.tendsto.comp b)
  exact ⟨⟪embed p,embed (F 0)⟫_ℂ,by simpa only [Function.comp_def,zero_add,zero_smul] using e⟩

theorem Cylinder.kernel (h : Cylinder m v F) (hm : 0 < m) (hc : rateH c ≠ 0) :
    (∀ r, limitNormal c m r v = 0) ↔ ∃ z : ℂ, v = z • seed := by
  constructor
  · intro k
    obtain ⟨u,e⟩ := (h.endpoint 1).rigid (by norm_num) hm.ne' (h.solution hm hc k)
      HalfFock.Oscillator.Profile.Fixed.one_positive
    refine ⟨u,?_⟩
    apply Subtype.ext
    funext z
    have hp := e (sigma z) (positive_clock z)
    rw [← map_smul] at hp
    rw [h.represents,HalfFock.embed_injective hp,w_smul,seed_apply]
    rfl
  · rintro ⟨z,rfl⟩ r
    rw [map_smul,vacuum,smul_zero]

theorem Cylinder.kernel_iff (h : Cylinder m v F) (hm : 0 < m) (hc : rateH c ≠ 0) :
    (∀ r, limitNormal c m r v = 0) ↔
    Solution m (rateH c) (fun σ => embed (F σ)) := by
  refine ⟨h.solution hm hc,fun k => ?_⟩
  obtain ⟨u,e⟩ := (h.endpoint 1).rigid (by norm_num) hm.ne' k
    HalfFock.Oscillator.Profile.Fixed.one_positive
  apply (h.kernel hm hc).mpr
  refine ⟨u,?_⟩
  apply Subtype.ext
  funext z
  have hp := e (sigma z) (positive_clock z)
  rw [← map_smul] at hp
  rw [h.represents,HalfFock.embed_injective hp,w_smul,seed_apply]
  rfl

#print axioms Cylinder.endpoint
#print axioms Cylinder.kernel
#print axioms Cylinder.kernel_iff

end ADM.Quantum.Response
