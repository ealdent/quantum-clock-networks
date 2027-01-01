import TorusCounterflowExclusion

/-! # Relative phases disappear from measurements with small tail commutators -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Counterflow
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory TorusSpace
open Charge (outside wave budget radius)
open Sector (Supported carrier carrier_iff Restricted vacuumSet)
open TorusAtlas.Clip.Defect (Escaped Regular)
open TorusAtlas.Clip.Boundary (particles)
open TorusRead (balanced balanced_unit)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window domain domain_iff)
open Chart (canonical)
variable {s c a r h : ℝ} {u : Atlas s c}

open TorusAtlas.Clip.Short (mix_factor detect)
variable {B : ScaleTT.Frame} {ρ : TorusQuantum.Width}
variable {p q : ↥neutral} {z : ℂ}

theorem expansion (H : End) (p q : ↥neutral) (hz : ‖z‖ = 1) :
    ⟪balanced p q z,H (balanced p q z)⟫_ℂ - (⟪p,H p⟫_ℂ + ⟪q,H q⟫_ℂ)/2 =
      (z * ⟪p,H q⟫_ℂ + conj z * ⟪q,H p⟫_ℂ)/2 := by
  have he : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1/2 := by
    rw [← Complex.ofReal_pow,TorusRead.half_sq]; norm_num
  have hz' : conj z * z = 1 := by rw [Complex.conj_mul',hz]; norm_num
  simp only [balanced,map_smul,map_add,inner_smul_left,Complex.conj_ofReal,inner_smul_right,
    inner_add_left,inner_add_right]
  linear_combination
    (⟪p,H p⟫_ℂ + z*⟪p,H q⟫_ℂ + conj z*⟪q,H p⟫_ℂ + conj z*z*⟪q,H q⟫_ℂ) * he +
    (⟪q,H q⟫_ℂ / 2) * hz'

theorem invisible (ha : Window u a) (hi : Inside B ρ a r) (hr : 0 < r)
    {H : ℝ → End} (hH : Regular 0 H) :
    Tendsto (fun h => ‖⟪launch r true h,H h (launch r false h)⟫_ℂ‖ +
      ‖⟪launch r false h,H h (launch r true h)⟫_ℂ‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht := branch B ρ ha hr (hi true)
  have hf := branch B ρ ha hr (hi false)
  have hn : -(r^2) ≠ r^2 := by nlinarith
  have hu := fun b => (localized hr b).unit
  have h1 := hH.decouple (hu true) (hu false) ht hf hn
  have h2 := hH.decouple (hu false) (hu true) hf ht hn.symm
  simpa only [norm_zero,add_zero] using h1.norm.add h2.norm

def signal (r : ℝ) (H : ℝ → End) (h : ℝ) (z : ℂ) := ⟪pair r z h,H h (pair r z h)⟫_ℂ

theorem phase_blind (ha : Window u a) (hi : Inside B ρ a r) (hr : 0 < r)
    {H : ℝ → End} (hH : Regular 0 H) :
    ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 →
      ‖signal r H h z - signal r H h w‖ < ε := by
  intro ε hε
  filter_upwards [(invisible ha hi hr hH).eventually (gt_mem_nhds hε)] with h he z w hz hw
  let p := launch r true h
  let q := launch r false h
  let m := (⟪p,H h p⟫_ℂ + ⟪q,H h q⟫_ℂ)/2
  have bound (x : ℂ) (hx : ‖x‖ = 1) : ‖signal r H h x - m‖ < ε/2 := by
    rw [signal,pair,expansion _ _ _ hx,norm_div,Complex.norm_ofNat]
    refine div_lt_div_of_pos_right ((norm_add_le _ _).trans_lt ?_) (by norm_num)
    rw [norm_mul,norm_mul,Complex.norm_conj,hx,one_mul,one_mul]
    exact he
  have he' := bound w hw
  rw [norm_sub_rev] at he'
  exact (norm_sub_le_norm_sub_add_norm_sub _ m _).trans_lt
    ((add_lt_add (bound z hz) he').trans_eq (add_halves _))

#print axioms expansion
#print axioms invisible
#print axioms phase_blind

end ADM.Quantum.AntiWick.Infinite.Packet.Counterflow
