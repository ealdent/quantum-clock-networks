import TorusSectorProbability

/-! # Recovering a charge sector by finite continuous observations -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Sector
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open MeasureTheory Charge
open TorusAtlas.Clip.Defect (Escaped limitFilter Concentrated large_sections small_h)
open TorusQuantum (Mode)
variable {K : Set Labels} {ψ : ℝ → ↥neutral} {x : ↥neutral} {h C B : ℝ}

variable (j : I) (q : ℝ)

def finite (S : Finset Site) := (gauge S j q).read (embed S)

def chargeError (ψ : ℝ → ↥neutral) (p : Finset Site × ℝ) :=
  mean (ψ p.2) (cost p.1 j q p.2)

theorem escaped_cost (hu : ∀ h > 0, ‖ψ h‖ = 1) :
    Escaped ψ j q ↔ Tendsto (chargeError j q ψ) limitFilter (𝓝 0) := by
  constructor
  · intro ht
    refine tendsto_order.2 ⟨fun r hr => Eventually.of_forall fun p => hr.trans_le
      (mean_nonneg _ fun μ => (cost_in _ _ _ _ μ).1),?_⟩
    intro r hr
    have he : 0 < r/3 := by positivity
    filter_upwards [ht (r/3) he (r/3) he,small_h.eventually self_mem_nhdsWithin] with p hp hh
    exact (cost_small (hu p.2 hh) he.le hp).trans_lt (by linarith)
  · intro hz δ hd η he
    have h₀ := mul_pos he (lt_min zero_lt_one hd)
    filter_upwards [hz.eventually (ge_mem_nhds h₀)] with p hp
    exact cost_controls hd hp

theorem transfer_iff {l : Filter (Finset Site × ℝ)}
    {f g : Finset Site × ℝ → ℝ} (ht : Tendsto (fun p => f p - g p) l (𝓝 0)) :
    Tendsto f l (𝓝 0) ↔ Tendsto g l (𝓝 0) := by
  constructor
  · intro hf
    simpa only [sub_zero,sub_sub_cancel] using hf.sub ht
  intro hg
  simpa only [add_zero,sub_add_cancel] using ht.add hg

theorem finite_iff (hc : IsCompact K) (hp : Supported K ψ) :
    Escaped ψ j q ↔
      Tendsto (fun p => (finite j q p.1).eval ψ p.2) limitFilter (𝓝 0) := by
  rw [escaped_cost j q hp.unit]
  symm
  refine transfer_iff (by_sections (f:=fun S h =>
    (finite j q S).eval ψ h - chargeError j q ψ (S,h)) fun S => ?_)
  refine (radial_limit (embed S) (gauge S j q) hc hp).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [sampled_eq _ _ _ (le_of_lt hh)]
  rfl

#print axioms escaped_cost
#print axioms transfer_iff
#print axioms finite_iff

end ADM.Quantum.AntiWick.Infinite.Packet.Sector
