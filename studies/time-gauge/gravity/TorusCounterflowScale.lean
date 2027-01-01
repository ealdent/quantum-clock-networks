import TorusCounterflowSites

/-! # Exact rounding with room for the ultraviolet quantum -/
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

/-- The low occupation is level + 2. The total particle count is level + 3. -/
def level (r h : ℝ) := ⌊r^2 / h⌋₊ - 3

def massAt (r h : ℝ) := h * ((level r h : ℝ) + 3)

theorem rounded (hr : 0 < r) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), r^2 - h < massAt r h ∧ massAt r h ≤ r^2 := by
  filter_upwards [Ioc_mem_nhdsGT (show 0 < r^2/3 by positivity)] with h hh
  have hp : 0 < h := hh.1
  have h3 : 3 ≤ ⌊r^2/h⌋₊ := Nat.le_floor (by
    rw [le_div_iff₀ hp]; norm_num; linarith [hh.2])
  have e : massAt r h = h * (⌊r^2/h⌋₊:ℝ) := by
    rw [massAt,level,Nat.cast_sub h3]
    norm_num
  rw [e]
  have h1 := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (r^2/h))
  have h2 := (le_div_iff₀ hp).mp (Nat.floor_le (show 0 ≤ r^2/h by positivity))
  constructor <;> linarith

theorem mass_limit (hr : 0 < r) :
    Tendsto (massAt r) (𝓝[>] (0:ℝ)) (𝓝 (r^2)) := by
  have hl : Tendsto (fun h => r^2 - h) (𝓝[>] (0:ℝ)) (𝓝 (r^2)) := by
    simpa using tendsto_const_nhds (x:=r^2) |>.sub
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    ((rounded hr).mono fun _ h => h.1.le) ((rounded hr).mono fun _ h => h.2)

theorem count_low (n : ℕ) (b : Bool) : (occ n b).count (low b) = n+2 := by
  simp [occ,high,low,(different n).symm,Multiset.count_nsmul]

theorem count_other (n : ℕ) (b : Bool) {i : AllMode} (hi : i ≠ low b) :
    (occ n b).count i ≤ 1 := by
  rw [occ,Multiset.count_cons,Multiset.count_nsmul,Multiset.count_singleton]
  simp [hi]
  split <;> decide

#print axioms rounded
#print axioms mass_limit
#print axioms count_low
#print axioms count_other

end ADM.Quantum.AntiWick.Infinite.Packet.Counterflow
