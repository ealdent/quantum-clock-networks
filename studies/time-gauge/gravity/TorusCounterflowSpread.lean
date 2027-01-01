import TorusCounterflow

/-! # A uniform failure of concentration at every center, even if the center depends on the retained set -/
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

open TorusAtlas.Clip.Defect (Concentrated limitFilter)
variable {B : ScaleTT.Frame} {ρ : TorusQuantum.Width} {z : ℂ}

theorem atom {x : ↥neutral} {μ : AllOcc} {q δ η : ℝ} {S : Finset Site}
    (hp : Concentrated S 0 q δ η h x) (hm : η < ‖x.val μ‖^2) :
    |outside S 0 (h,μ) - q| < δ := by
  by_contra! hn
  exact (not_le.mpr hm) (by
    have h0 := hp {μ} (fun j hj => by rw [Finset.mem_singleton.mp hj]; exact hn)
    rwa [Finset.sum_singleton] at h0)

theorem atom_launch (r h : ℝ) (b : Bool) :
    ‖(launch r b h).val (occ (level r h) b)‖^2 = 1 := by
  rw [← basis_left]
  simp only [launch,packet,ket,orthonormal_iff_ite.mp (basis AllMode).orthonormal,
    if_true,norm_one,one_pow]

theorem split_mass (r h : ℝ) (hz : ‖z‖ = 1) (b : Bool) :
    ‖(pair r z h).val (occ (level r h) b)‖^2 = 1/2 := by
  rw [weights r h hz]
  cases b <;> simp [occ_ne,Ne.symm (occ_ne _)]

theorem spread (ha : Window u a) (hi : Inside B ρ a r) (hr : 0 < r) (hz : ‖z‖ = 1)
    {δ η : ℝ} (hd : δ < r^2) (he : η < 1/2) :
    ∀ᶠ p in limitFilter, ∀ q : ℝ, ¬ Concentrated p.1 0 q δ η p.2 (pair r z p.2) := by
  let d := r^2 - δ
  have hp : 0 < d := sub_pos.mpr hd
  have ht := branch B ρ ha hr (hi true)
  have hf := branch B ρ ha hr (hi false)
  filter_upwards [ht d hp (1/2) (by norm_num),hf d hp (1/2) (by norm_num)] with p h₁ h₂ q hc
  have h1 := (abs_lt.mp (atom h₁ (μ:=occ (level r p.2) true) (by
    change 1/2 < ‖(launch r true p.2).val _‖^2
    rw [atom_launch]; norm_num))).2
  have h2 := (abs_lt.mp (atom h₂ (μ:=occ (level r p.2) false) (by
    change 1/2 < ‖(launch r false p.2).val _‖^2
    rw [atom_launch]; norm_num))).1
  have h3 := (abs_lt.mp (atom hc (μ:=occ (level r p.2) true) (by rw [split_mass _ _ hz]; exact he))).1
  have h4 := (abs_lt.mp (atom hc (μ:=occ (level r p.2) false) (by rw [split_mass _ _ hz]; exact he))).2
  simp only [Bool.false_eq_true,if_true,if_false,d] at h1 h2
  linarith only [h1,h2,h3,h4]

#print axioms atom
#print axioms atom_launch
#print axioms split_mass
#print axioms spread

end ADM.Quantum.AntiWick.Infinite.Packet.Counterflow
