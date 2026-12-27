import Formal.ClockWindowCertCombine

/-!
Sufficient data for a whole closed cell. Only the frequency bounds,
base phases, rounded powers and the verified integer polynomial
are inputs to the pointwise positivity theorem.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Real
variable {A G I : Type} [Fintype A]
variable {E : I → ℝ} {a L H r : ℝ} {ω : G → ℝ}

variable [Fintype G]

structure Cell (ω c : G → ℝ) (t h : ℝ) where
  angle : G → ℝ
  phase : G → ℂ
  power : G → ℕ → ℝ
  ε : ℝ
  u : ℝ
  e : ℝ
  scale : ℝ
  size : ∀ i, |ω i*h| ≤ 4
  bound : ∀ i, |angle i| ≤ 4
  precision : ∀ i, |ω i*h-angle i| ≤ 5*ε
  multiplier : ∀ i, ‖cis (ω i*t) - phase i‖ ≤ u
  limit : u ≤ 1
  rounding : ∀ i k, k ≤ 36 → |coeff k (angle i)-power i k| ≤ ε
  slack : loss 36 u ε ≤ e
  positive : 0 < scale
  proof : Verified 36 (convertPower 36 (fun k =>
    scale * adjusted c (fun i j => signedPart (phase i) j * power i j) e k))

theorem Cell.sound {c : G → ℝ} {t h v : ℝ} (b : Cell ω c t h)
    (p : v ∈ Set.Icc 0 1) : 0 < polynomial ω c (t+h*v) := by
  let f (i : G) (k : ℕ) := signedPart (b.phase i) k * b.power i k
  have k (i : G) : |cos (ω i*(t+h*v))-eval 36 (f i) v| ≤ b.e := by
    rw [mul_add,← mul_assoc]
    exact (enclosure (by decide : 6 ≤ 36) p (b.size i) (b.bound i) small_table
      (b.precision i) (b.multiplier i) b.limit (b.power i) (b.rounding i)).trans b.slack
  have j := scaled (p:=adjusted c f b.e) b.positive b.proof p
  exact j.trans_le (aggregate k)

end ClockNetwork.WindowCert
