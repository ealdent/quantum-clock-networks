import GowdyOrbitClockRatio

/-! # Calibrating only those selected harmonics whose pure momentum label vanishes -/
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

open OrbitPilot
open Real (sqrt)

def width (b A : ℝ) := b*sqrt A

theorem width_ge {b A : ℝ} (hb : 1 ≤ b) (hA : 1 ≤ A) : b ≤ width b A :=
  le_mul_of_one_le_right (zero_le_one.trans hb) (Real.one_le_sqrt.mpr hA)

theorem launch_power (b : ℝ) {A : ℝ} (hA : 1 ≤ A) : power (width b A) A = b^2*A^2 := by
  rw [power,width,mul_pow,Real.sq_sqrt (zero_le_one.trans hA)]
  ring

def addX (S : Finset ℕ) (X Y : ℕ → ℝ) (b A : ℝ) := Xnew S X Y (width b A)

def addY (S : Finset ℕ) (X Y : ℕ → ℝ) (b A : ℝ) := Ynew S X Y (width b A)

theorem width_top {b : ℝ} (hb : 1 ≤ b) : Tendsto (width b) atTop atTop := by
  have hs : Tendsto sqrt atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [eventually_ge_atTop (a^2)] with x hx
    exact (le_abs_self a).trans (by simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hx)
  exact hs.const_mul_atTop (zero_lt_one.trans_le hb)

/-- Preparatory change in the classical mode labels before amplitude multiplication. -/
theorem cost {b : ℝ} (hb : 1 ≤ b) (S : Finset ℕ) (X Y : ℕ → ℝ) (T : ℝ → Finset ℕ) :
    Tendsto (fun A => budget (T A) (addX S X Y b A - X) (addY S X Y b A - Y))
      atTop (𝓝 0) := by
  have h := width_top hb
  exact squeeze_zero (fun _ => OrbitPack.budget_nonneg _ _ _)
    (fun A => disturbance S (T A) X Y (width b A))
    (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp h))

theorem supplemented (d : Design K) (hK : IsCompact K) (hb : ∀ S, budget S X Y ≤ B) :
    ∃ b : ℝ, 1 ≤ b ∧
      Reports K (fun A => source (addX d.sites X Y b A) (addY d.sites X Y b A) (width b A) A)
        (fun A => reader d hK (addX d.sites X Y b A) (addY d.sites X Y b A)
          (width b A) A) ratio := by
  obtain ⟨b,hb'⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and
    (radius_eventually d.sites X Y))
  have h₀ := (hb' b le_rfl).1
  have h (A : ℝ) (ha : 1 ≤ A) := hb' (width b A) (width_ge h₀ ha)
  exact ⟨b,h₀,ratio_rate d hK _ _ _ (fun A ha => (h A ha).1) (fun A ha => (h A ha).2)
    (fun A ha => budget_bound d.sites hb (h A ha).1)⟩

#print axioms width_ge
#print axioms launch_power
#print axioms width_top
#print axioms cost
#print axioms supplemented

end ADM.Gowdy.OrbitClock
