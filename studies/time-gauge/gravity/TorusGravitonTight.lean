import TorusGravitonLocal
import TorusGravitonQuadrature

/-! # Uniform control of the occupation tail on any high-frequency band -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral embed law vacuum)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Coord cutoff weaken)
open TorusAtlas.Clip (Window data data_mem domain compactSet mem_compactSet cutoff_mem rawQ rawP)
open TorusQuantum (Mode)
open Real (exp)
variable {s c a r t J m : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}
open Fluct (Family)
open AntiWick.Infinite (Space)
variable {k T : ℝ} {i : Site} {R : Family}

open AntiWick.Infinite (End)
open Sample (ev ev_eq ev_real Hilbert)
variable {N : ℕ} {x : Hilbert} {y ε : ℝ}

def scale (s c : ℝ) : ℝ := (-4/c) * exp (-s)

theorem scale_ne (s : ℝ) (hc : c ≠ 0) : scale s c ≠ 0 :=
  mul_ne_zero (div_ne_zero (by norm_num) hc) (Real.exp_pos _).ne'

theorem at_high_freq (hc : c ≠ 0) (s : ℝ) {n : ℕ} (hn : 0 < n)
    (hi : (n:ℝ) ≤ siteFreq i) (t : ℝ) :
    ‖v (gain s c i) t - (Sample.signal t : ℂ)‖ ≤ (2 / |scale s c|) / n := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [Sample.signal,Complex.ofReal_neg]
  refine (v_bound (gain_ne hc s i) t).trans ?_
  rw [div_div]
  change 2 / |scale s c * siteFreq i| ≤ _
  rw [abs_mul,abs_of_pos (siteFreq_pos i)]
  exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (abs_pos.mpr (scale_ne s hc)) hp)
    (mul_le_mul_of_nonneg_left hi (abs_nonneg _))

theorem signal_size (ht : |t| ≤ a) : |Sample.signal t| ≤ Real.tanh a := by
  have hu := Sample.signal_anti.antitone (abs_le.mp ht).2
  have hl := Sample.signal_anti.antitone (abs_le.mp ht).1
  rw [show Sample.signal (-a) = Real.tanh a by simp [Sample.signal,Real.tanh_neg]] at hl
  exact abs_le.mpr ⟨hu,hl⟩

theorem tight (hc : c ≠ 0) (s : ℝ) (ha : 0 ≤ a) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ i : Site, (n:ℝ) ≤ siteFreq i →
      ∀ t : ℝ, |t| ≤ a → ‖v (gain s c i) t‖ ≤ r := by
  have ht : Real.tanh a < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh,div_lt_one (Real.cosh_pos a)]
    exact Real.sinh_lt_cosh a
  let r := (1 + Real.tanh a)/2
  have hp : 0 ≤ Real.tanh a := (abs_nonneg _).trans
    (signal_size (t:=0) (by simpa using ha))
  have h1 : Real.tanh a < r := by unfold r; linarith only [ht]
  have hd : Tendsto (fun n : ℕ => (2 / |scale s c|) / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨r,hp.trans h1.le,by unfold r; linarith only [ht],?_⟩
  filter_upwards [eventually_gt_atTop 0,hd.eventually (gt_mem_nhds (sub_pos.mpr h1))]
    with n hn hd' i hi t ht'
  have hb := (norm_le_norm_sub_add (v (gain s c i) t) (Sample.signal t:ℂ)).trans
    (add_le_add (at_high_freq hc s hn hi t) (le_refl _))
  rw [Complex.norm_real,Real.norm_eq_abs] at hb
  exact hb.trans ((add_le_add hd'.le (signal_size ht')).trans_eq (sub_add_cancel _ _))

#print axioms scale_ne
#print axioms at_high_freq
#print axioms signal_size
#print axioms tight

end ADM.Quantum.Osgood.Pair
