import GowdyLocalQuantum
import GowdyLocalCode
import GowdySingleRisk

/-! # An area detector with a fixed setting independent of the unknown amplitude -/
noncomputable section
namespace ADM.Gowdy.LocalRead
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Physical Weyl Set
open OrbitMeter (radius)
open OrbitPack (budget)
open OrbitClock (out)
open LocalCode (Design Setting Letter Separates rectangle)
open Single (Instrument trial dial trial_err mix mix_sq Tape shots shots_bound trial_symm err)
open Single.Design (lengthFor length_bounds)
open scoped InnerProductSpace
variable {K : Set Single.Point} {X Y : ℕ → ℝ} {r B C δ : ℝ}
variable {i : ℕ} {s : Time}

/-- The pulse setting does not use either unknown. -/
def tests (d : Design i s K) (r : ℝ) (a : Setting) :=
  dial i a.val (d.c/r)

def device (d : Design i s K) (r : ℝ) : Instrument Letter fixed :=
  trial (tests d r)

def measure (d : Design i s K) (r : ℝ) (n : ℕ) : Instrument (Tape Letter n) fixed :=
  shots (device d r) n

theorem disturbance (d : Design i s K) (B : ℝ) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Y : ℕ → ℝ} {r : ℝ}, 1 ≤ r → (∀ S, budget S X Y ≤ B) →
      ∀ z ∈ K, radius X Y i = z.1.val →
        err (device d r) (d.code.pred z) (out X Y r (s,z.2)) ≤ C/r := by
  obtain ⟨D,hD,h⟩ := LocalQuantum.residual i s d.c B hK
  refine ⟨4*D,by positivity,?_⟩
  intro X Y r hr hb z hz hρ
  refine (trial_err (tests d r) (d.readings z) (out X Y r (s,z.2))).trans ?_
  have hle := Finset.sum_le_sum (s:=Finset.univ) (fun j : Setting => fun _ =>
    mul_le_mul_of_nonneg_left (h hr hb z hz hρ j.val j.property) (by norm_num : (0:ℝ) ≤ 4))
  refine (mul_le_mul_of_nonneg_left hle (sq_nonneg (mix Setting))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←mul_assoc,mul_comm (mix _ ^ 2),mix_sq,
    one_mul,←mul_div_assoc]

#print axioms disturbance

end ADM.Gowdy.LocalRead
