import SliceBranchDark
import TorusPacket

/-! # Zero belongs to the approximate spectrum at every positive Planck scale -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Branch.Dark
open Quantum Quantum.AntiWick.Infinite
open Quantum.AntiWick.Infinite.Packet (Labels Localized Balanced)
open Quantum.Osgood (shearP shearX)
variable {a p₁ p₂ h : ℝ} (ρ : TorusQuantum.Width) (j : Fin 5)
theorem opens (ha : 0 < a) (hp : p₁ ≠ p₂) (hh : 0 < h) :
    ∃ U ∈ 𝓝 (ray p₁ p₂), ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ y : Labels, Real.sqrt r • y ∈ U →
      (detector a ρ j p₁ p₂).value (Real.sqrt h • y) = 0 := by
  let X := left a ρ j
  let P := moveP p₁ p₂ ρ j
  let z := ray p₁ p₂
  have hx : 0 < X z := (ray_inside ρ j ha hp).1
  have hm : 0 < P z := (ray_inside ρ j ha hp).2
  have cx : Continuous X := by unfold X left; fun_prop
  have cm : Continuous P := by unfold P moveP; fun_prop
  refine ⟨{x | X z / 2 < X x} ∩ {x | P z / 2 < P x},
    inter_mem (cx.continuousAt.preimage_mem_nhds (lt_mem_nhds (half_lt_self hx)))
      (cm.continuousAt.preimage_mem_nhds (lt_mem_nhds (half_lt_self hm))),?_⟩
  have hs : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto
  have hs' (b : ℝ) {c : ℝ} (hc : 0 < c) :
      ∀ᶠ r : ℝ in 𝓝[>] 0, Real.sqrt r * b < Real.sqrt h * c :=
    (hs.mul_const b).eventually (gt_mem_nhds (by rw [zero_mul]; positivity))
  filter_upwards [self_mem_nhdsWithin,hs' 1 (half_pos hx),
    hs' (3/4 + p₂/(p₁-p₂)) (half_pos hm)] with r hr h₁ h₂ y hy
  have he {b c d : ℝ} (h₁ : Real.sqrt r * b < Real.sqrt h * c)
      (h₂ : c < Real.sqrt r * d) : b ≤ Real.sqrt h * d := by
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr (show 0 < r from hr))
    rw [mul_left_comm]
    exact (h₁.trans (mul_lt_mul_of_pos_left h₂ (Real.sqrt_pos.mpr hh))).le
  apply silent
  · apply he h₁
    have h' : X z/2 < X (Real.sqrt r • y) := hy.1
    simpa only [X,left,Pi.smul_apply,map_smul,smul_eq_mul,mul_neg,
      mul_left_comm a⁻¹] using h'
  · apply he h₂
    have h' : P z/2 < P (Real.sqrt r • y) := hy.2
    simpa only [P,moveP,Pi.smul_apply,map_smul,smul_eq_mul,mul_div_assoc] using h'

theorem approximate_zero (ha : 0 < a) (hp : p₁ ≠ p₂) (hh : 0 < h) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : ↥neutral, ‖x‖ = 1 ∧ ‖meter a ρ j p₁ p₂ h x‖ < ε := by
  let F := (detector a ρ j p₁ p₂).dilate (Real.sqrt h)
  have hl := Packet.launch_localized (balanced p₁ p₂)
  have he := hl.varying (fun _ => F.value) (fun _ => F.measurable)
    (fun _ => F.bounded) (fun _ => F.invariant) 0 (by
      intro δ hd
      obtain ⟨U,hu,hv⟩ := opens ρ j ha hp hh
      refine ⟨U,hu,?_⟩
      filter_upwards [hv] with r hr y hy
      change |(detector a ρ j p₁ p₂).value (Real.sqrt h • y) - 0| < δ
      rwa [hr y hy,sub_zero,abs_zero])
  have hr₀ : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hv⟩ := (hr₀.and (he.eventually (gt_mem_nhds hε))).exists
  refine ⟨_,hl.unit r hr,?_⟩
  simpa only [Complex.ofReal_zero,zero_smul,sub_zero] using hv
#print axioms opens
#print axioms approximate_zero

end Branch.Dark

end ADM.Slice
