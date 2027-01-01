import GowdyOrbitClockRisk
import GowdySingleReports

/-! # Calibration and reporting from a single preparation -/
noncomputable section
namespace ADM.Gowdy.OrbitClock
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Single Physical OrbitMeter
open OrbitPack (budget reserve reserve_pos)
open Set
open scoped InnerProductSpace
variable {K : Set Single.Point} {X Y : ℕ → ℝ} {r B C δ : ℝ}

open scoped Classical
open Design (lengthFor)
open Endpoints.Tomography (logs)

/-- A choice of amplitudes known at launch. Argument A is the effective resource. -/
def power (w A : ℝ) : ℝ := A*w^2

theorem effective {w A : ℝ} (hw : 1 ≤ w) : power w A * (1/w)^2 = A := by
  have hw' := zero_lt_one.trans_le hw
  unfold power
  field_simp

theorem power_ge {w A : ℝ} (hw : 1 ≤ w) (ha : 1 ≤ A) : 1 ≤ power w A :=
  one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ hw)

/-- The finite detector uses only the known preparation and the calibration set. -/
def reader (d : Design K) (hK : IsCompact K) (X Y : ℕ → ℝ) (w A : ℝ) : Reader where
  Outcome := Tape d.Letter (lengthFor A)
  device := measure d X Y (power w A) (lengthFor A)
  table := d.table hK (lengthFor A)

def source (X Y : ℕ → ℝ) (w A : ℝ) := OrbitLimit.prepared X Y (power w A)

theorem source_unit (X Y : ℕ → ℝ) (w A : ℝ) : ‖source X Y w A‖ = 1 :=
  OrbitLimit.prepared_unit _ _ _

theorem within (d : Design K) (hK : IsCompact K) (x y : ℝ → ℕ → ℝ) (w : ℝ → ℝ) :
    Within K (fun A => reader d hK (x A) (y A) (w A) A) := by
  rintro ⟨z,hz⟩ A j
  change restore (logs (d.code.decode hK _ j)) ∈ K
  rw [restore_logs]
  exact (d.code.decode_fit hK hz _ j).1

theorem faithful (d : Design K) (hK : IsCompact K) (x y : ℝ → ℕ → ℝ) (w : ℝ → ℝ)
    (hw : ∀ A, 1 ≤ A → 1 ≤ w A)
    (hm : ∀ A, 1 ≤ A → ∀ i ∈ d.sites, 1/w A ≤ radius (x A) (y A) i)
    (hb : ∀ A, 1 ≤ A → ∀ S, budget S (x A) (y A) ≤ B) :
    Faithful K (fun A => source (x A) (y A) (w A) A)
      (fun A => reader d hK (x A) (y A) (w A) A) := by
  intro W hd
  obtain ⟨D,hD,h⟩ := rate d hK hd B
  refine ⟨D,hD,fun A ha z hz => ?_⟩
  have hg := hw A ha
  have hδ := one_div_pos.mpr (zero_lt_one.trans_le hg)
  have hi := h (power_ge hg ha) hδ (by rw [effective hg]; exact ha) (hm A ha) (hb A ha) z hz
  rw [effective hg] at hi
  simpa only [Reader.penalty,reader,source,Design.table,restore_logs,miss,out,Code.bad] using hi

#print axioms effective
#print axioms power_ge
#print axioms source_unit
#print axioms within
#print axioms faithful

end ADM.Gowdy.OrbitClock
