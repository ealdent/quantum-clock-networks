import TorusDefectProbability

/-! # Conservation of momentum escape in probability for moving and iterated limits -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Defect
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open AntiWick (turn character Invariant)
open AntiWick.Infinite (AllMode AllOcc neutral component physical)
open AntiWick.Infinite.Packet (Localized drift)
open AntiWick.Infinite.Packet.Charge (occupationLaw omitted outside)
open TorusUnitary (Path)
variable {s c a : ℝ} {u : Atlas s c} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open AntiWick.Infinite.Packet.Charge (ball)
variable {T q : ℝ} {ha : Window u a}
variable {ι : Type*} {l : Filter ι} {h : ι → ℝ} {S : ι → Finset Site}
    {ψ φ : ι → ↥neutral} {j : I}

/-- Probability tolerance is chosen before the retained set. -/
def Tail (l : Filter ι) (S : ι → Finset Site) (h : ι → ℝ)
    (ψ : ι → ↥neutral) (j : I) (q : ℝ) :=
  ∀ δ > 0, ∀ η > 0, ∀ᶠ n in l, Concentrated (S n) j q δ η (h n) (ψ n)

theorem Tail.propagate (ht : Tail l S h ψ j q) (hS : Tendsto S l atTop)
    (hh : ∀ᶠ n in l, 0 < h n) (hm : ∀ᶠ n in l, Moves ha T (h n) (ψ n) (φ n)) :
    Tail l S h φ j q := by
  intro δ hd η he
  let ε := Real.sqrt η / 2
  have hp : 0 < ε := half_pos (Real.sqrt_pos.mpr he)
  obtain ⟨L,hL⟩ := weak_bound ha
  have hlim : Tendsto (fun R : ℝ => 2*a*L*T*(2/δ)/R^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  obtain ⟨R,hR,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hlim.eventually (ge_mem_nhds hp))).exists
  filter_upwards [hS.eventually (eventually_ge_atTop (ball R)),hh,hm,
    ht (δ*ε/4) (by positivity) (ε^2/16) (by positivity)] with n hs hn hM hP
  have hs' := hM.transfer hn hL hR hs hd hp hb hP
  rwa [show (2*ε)^2 = η by unfold ε; rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0),
    Real.sq_sqrt he.le]] at hs'

theorem tail_iff (hS : Tendsto S l atTop) (hh : ∀ᶠ n in l, 0 < h n)
    (hm : ∀ᶠ n in l, Moves ha T (h n) (ψ n) (φ n)) :
    Tail l S h ψ j q ↔ Tail l S h φ j q :=
  ⟨fun h => h.propagate hS hh hm,fun h => h.propagate hS hh (hm.mono fun _ hv => hv.reverse)⟩

#print axioms Tail.propagate
#print axioms tail_iff

end ADM.Quantum.TorusAtlas.Clip.Defect
