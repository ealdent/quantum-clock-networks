import TorusGravitonEdgeObserve
import TorusGravitonEdgeDecodeClosure

/-! # Uniform inference with one preparation and four wavelengths -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End)
open Sample (Hilbert)
open Real (exp)
variable {s c a x t k q p h D C ε η : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {N L : ℕ} {i : Site} {y : Hilbert}
  {z : ℂ} {ψ : ℝ → Hilbert}

variable {K P : Set Parameters} {F : Parameters → ℝ} {δ : ℝ}

/-- Score the records with the same nearest-signature decoder for all
endpoints, both branches, all reports and all accuracies. -/
def estimate (K : Set Parameters) (N : ℕ) (o : Record N) : Parameters := read K (reading N o)

def risk (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h x t : ℝ) (N : ℕ) (S : Finset (Record N)) : ℝ :=
  Sample.ev (travel β ρ w h x (input N) t) (event N S)

theorem risk_range (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (h x t : ℝ) (N : ℕ) (S : Finset (Record N)) :
    risk β ρ w h x t N S ∈ Icc (0:ℝ) 1 := by
  have he := ArrayMeter.event_range (meter_sa (depth N)) (meter_norm (depth N))
    (meter_commute _) (N+1) (travel β ρ w h x (input N) t) S
  rw [travel_unit β ρ w h x t (prepared N).unit,one_pow] at he
  exact he

/-- A single threshold works over both dates, every matched representation
of the same chart, and every bad subset with the given tolerance. -/
theorem uniform_risk (w : Window u a) (ρ : TorusQuantum.Width)
    (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ x t : ℝ, |x| ≤ a → |t| ≤ a →
      ∀ S, Reject (cap h) (scale s c,x,t) η S → risk β ρ w h x t (cap h) S < δ := by
  obtain ⟨C,_,hc⟩ := reading_bound w ρ
  have ht : Tendsto (fun h => (C / ((cap h:ℝ)+1)) / η^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Function.comp_apply,mul_one_div,zero_div,mul_zero] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat.comp cap_limit).const_mul C).div_const (η^2)
  filter_upwards [Ioc_mem_nhdsGT (pow_pos (inv_pos.mpr (allowance_positive s)) 2),
    Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),ht.eventually (gt_mem_nhds hδ)]
    with h ha hu he β hm x t hx ht S hS
  exact (hc β hm h ha.1 ha.2 _ (cap_budget hu.1 hu.2) x t hx ht η hη S hS).trans_lt he

def misses (K : Set Parameters) (F : Parameters → ℝ) (N : ℕ) (p : Parameters) (ε : ℝ) :=
  Finset.univ.filter (fun o : Record N => ε ≤ |F (estimate K N o) - F p|)

def Reads (w : Window u a) (ρ : TorusQuantum.Width) (K P : Set Parameters)
    (F : Parameters → ℝ) : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ →
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ x t : ℝ, |x| ≤ a → |t| ≤ a → (scale s c,x,t) ∈ P →
        risk β ρ w h x t (cap h) (misses K F (cap h) (scale s c,x,t) ε) < δ

theorem reads_on (w : Window u a) (ρ : TorusQuantum.Width)
    (hK : IsCompact K) (hn : ∀ p ∈ K, p.1 ≠ 0) (hP : IsCompact P) (hsub : P ⊆ K)
    (hF : ContinuousOn F K)
    (hz : ∀ p ∈ K, ∀ q ∈ P, p.2.1 = p.2.2 → q.2.1 = q.2.2 → F p = F q) :
    Reads w ρ K P F := by
  intro ε δ hε hδ
  obtain ⟨η,hη,hcal⟩ := calibrate_on hK hn hP hsub hF hz hε
  filter_upwards [uniform_risk w ρ hη hδ] with h hh β hm x t hx ht hp
  refine hh β hm x t hx ht _ ?_
  intro o hr hf
  exact (not_lt.mpr (Finset.mem_filter.mp hf).2) (hcal _ hp _ hr)

/-- Simultaneous estimation of k, x and t, including the sign of k,
whenever the true set is compact and omits the zero-duration diagonal. -/
theorem ordered_endpoints (w : Window u a) (ρ : TorusQuantum.Width)
    (hK : IsCompact K) (hn : ∀ p ∈ K, p.1 ≠ 0) (hP : IsCompact P) (hsub : P ⊆ K)
    (ha : ∀ p ∈ P, p.2.1 ≠ p.2.2) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ x t : ℝ, |x| ≤ a → |t| ≤ a → (scale s c,x,t) ∈ P →
        risk β ρ w h x t (cap h) (Finset.univ.filter fun o =>
          ε ≤ dist (estimate K (cap h) o) (scale s c,x,t)) < δ := by
  obtain ⟨η,hη,hcal⟩ := triple_on hK hn hP hsub ha hε
  filter_upwards [uniform_risk w ρ hη hδ] with h hh β hm x t hx ht hp
  refine hh β hm x t hx ht _ ?_
  intro o hr hf
  exact (not_lt.mpr (Finset.mem_filter.mp hf).2) (hcal _ hp _ hr)

#print axioms risk_range
#print axioms uniform_risk
#print axioms reads_on
#print axioms ordered_endpoints

end ADM.Quantum.Osgood.Pair.Edge
