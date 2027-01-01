import GowdyOrbitClockBase

/-! # A calibrated finite instrument on the infinite tower -/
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

def device (d : Design K) (X Y : ℕ → ℝ) (r : ℝ) : Instrument d.Letter fixed :=
  trial (OrbitMeter.tests d X Y r)

def measure (d : Design K) (X Y : ℕ → ℝ) (r : ℝ) (n : ℕ) : Instrument (Tape d.Letter n) fixed :=
  shots (device d X Y r) n

theorem local_bound (d : Design K) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Y : ℕ → ℝ} {r B δ : ℝ}, 1 ≤ r → 0 < δ →
      (∀ i ∈ d.sites, δ ≤ radius X Y i) → (∀ S, budget S X Y ≤ B) →
      ∀ z ∈ K, err (device d X Y r) (d.code.pred z) (out X Y r z) ≤
        C / (reserve B * r * δ^2) := by
  obtain ⟨D,hD,h⟩ := residual d hK
  refine ⟨4*D,by positivity,?_⟩
  intro X Y r B δ hr hδ hradius hb z hz
  refine (trial_err (OrbitMeter.tests d X Y r) (d.readings z) (out X Y r z)).trans ?_
  have hle := Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (h hr hδ hradius hb z hz j) (by norm_num : (0:ℝ) ≤ 4))
  refine (mul_le_mul_of_nonneg_left hle (sq_nonneg (mix d.Setting))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←mul_assoc,mul_comm (mix _ ^ 2),mix_sq,
    one_mul,←mul_div_assoc]

#print axioms local_bound

end ADM.Gowdy.OrbitClock
