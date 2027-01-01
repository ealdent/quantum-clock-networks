import TorusQuadraticTransport

/-! # Local strong dynamics of the genuinely nonlinear reduced vacuum theory. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (AllMode neutral End Space)
open TorusUnitary (Path)
open TorusUnitary (Limit)
open AntiWick.Infinite (AllOcc)
open AntiWick.Infinite.Occupation (ParticleCap)
variable {a s c : ℝ} {u : Atlas s c}

variable (ρ : TorusQuantum.Width) (w : Window u a) {A : Finset Site}

/-- No tuning of the apparatus with the reading. For a fixed bounded
operation on finitely many pairs, the full Heisenberg motion converges
strongly on compact sets of input vectors throughout the chart. -/
theorem local_limit {P : End} (hp : Supported A P) {K : Set ↥neutral}
    (hK : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ t, |t| ≤ a →
      ‖pull (clockU (atPlanck β h) ρ w) P t t x - transport s c A 0 t P x‖ < ε := by
  let η := ε / (‖P‖ + 1)
  have hη : 0 < η := by unfold η; positivity
  let K' := (fun p : ℝ × ↥neutral => transport s c A 0 p.1 P p.2) '' (Icc (-a) a ×ˢ K)
  have hc : IsCompact K' := transport_image s c A a P hK
  filter_upwards [hybrid_compact ρ w A hK hη,hybrid_compact ρ w A hc hη]
    with h h1 h2 β hm x hx t ht
  let y := transport s c A 0 t P x
  have hy : y ∈ K' := ⟨(t,x),⟨abs_le.mp ht,hx⟩,rfl⟩
  have hb := strong_transfer ρ w A hp (atPlanck β h) x y t
  rw [← transport_pull,show transport s c A 0 t P x = y from rfl,
    sub_self,norm_zero,zero_add] at hb
  refine hb.trans_lt (lt_of_lt_of_eq (add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left (h1 β hm x hx t ht).le (norm_nonneg P)) (h2 β hm y hy t ht)) ?_)
  rw [← add_one_mul]
  exact mul_div_cancel₀ ε (by positivity : ‖P‖ + 1 ≠ 0)

theorem local_tendsto {P : End} (hp : Supported A P) (β : ScaleTT.Frame)
    (hm : Pair.Matched s β) (x : ↥neutral) {t : ℝ} (ht : |t| ≤ a) :
    Tendsto (fun h => pull (clockU (atPlanck β h) ρ w) P t t x)
      (𝓝[>] 0) (𝓝 (transport s c A 0 t P x)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [local_limit ρ w hp (K := {x}) isCompact_singleton he] with h hh
  rw [dist_eq_norm]
  exact hh β hm x rfl t ht
#print axioms local_limit
#print axioms local_tendsto

end ADM.Quantum.Osgood.Quadratic
