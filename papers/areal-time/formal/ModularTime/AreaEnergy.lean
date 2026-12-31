import ModularTime.AreaConvention
import ModularTime.AreaMassless

/-! At weight one the condition is exactly finiteness of the scaled
instantaneous Hamiltonian after subtraction of its vacuum contribution.
This equivalence is at a fixed positive area. -/
noncomputable section
namespace ModularTime.Gowdy.Dilation
open Real Set Filter Cov
open scoped Topology
set_option maxHeartbeats 900000

def modeEnergy (v u : ℝ) (V : Cov) :=
  (V.Q + (rate v u)^2*V.P - 2*rate v u)/(2*u)
def inst (v : ℝ) (i : ℕ) := Cov.ref (rate v (tick i)) 0
def energy (v : ℝ) (V : Family) := Summable fun i => modeEnergy v (tick i) (V i)

theorem energy_id (v u : ℝ) (V : Cov) :
    modeEnergy v u V = rate v u / 2 * ((Cov.ref (rate v u) 0).loss V/u) := by
  rw [Cov.ref_loss (rate_pos _ _)]
  have h := rate_pos v u
  unfold modeEnergy
  by_cases hu : u = 0
  · simp [hu]
  field_simp
  ring

theorem energy_iff {V : Family} (hv : ∀ i, (V i).phys) (v : ℝ) :
    energy v V ↔ domain 1 (inst v) V := by
  unfold domain inst
  rw [show (1:ℝ) = ((1:ℕ):ℝ) by norm_num,budget.nat]
  simp only [pow_one]
  unfold energy
  simp_rw [energy_id]
  have ha (i : ℕ) : 0 ≤ (Cov.ref (rate v (tick i)) 0).loss (V i)/tick i :=
    div_nonneg (Cov.nonneg (ref_ground (rate_pos _ _) _) (hv i)) (tick_pos i).le
  constructor
  · intro h
    apply Summable.of_nonneg_of_le ha _ (h.mul_left 2)
    intro i
    have hl : 1 ≤ rate v (tick i) := by
      unfold rate
      exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
    linarith only [mul_le_mul_of_nonneg_right hl (ha i)]
  · intro h
    have hl (i : ℕ) : rate v (tick i) ≤ rate v 1 := by
      unfold rate
      have ht := tick_pos i
      have hu := tick_unit i
      gcongr
    apply Summable.of_nonneg_of_le (fun i =>
      mul_nonneg (by have := rate_pos v (tick i); positivity) (ha i)) _ (h.mul_left (rate v 1/2))
    exact fun i => mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hl i) (by norm_num)) (ha i)

theorem energy_bits {v : ℝ} {V : Family} {p : ℕ → ℝ} (hv : ∀ i, (V i).phys)
    (he : energy v V)
    (hobs : ∀ i, (p i - models 0 v (v/2) i)^2 ≤ (inst v i).loss (V i)/2) :
    discrepancy 1 p (models 0 v (v/2)) := by
  have h := (energy_iff hv v).mp he
  unfold domain budget at h
  unfold discrepancy budget
  apply Summable.of_nonneg_of_le (fun i =>
    mul_nonneg (Real.rpow_pos_of_pos (tick_pos i) _).le (sq_nonneg _)) _ h
  intro i
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos (tick_pos i) _).le
  linarith only [hobs i,sq_nonneg (p i - models 0 v (v/2) i)]

theorem energy_identifies {v w : ℝ} {V W : Family} {p : ℕ → ℝ}
    (hv : ∀ i, (V i).phys) (hw : ∀ i, (W i).phys)
    (he : energy v V) (hf : energy w W)
    (h₁ : ∀ i, (p i - models 0 v (v/2) i)^2 ≤ (inst v i).loss (V i)/2)
    (h₂ : ∀ i, (p i - models 0 w (w/2) i)^2 ≤ (inst w i).loss (W i)/2) :
    v = w := known_momentum le_rfl (energy_bits hv he h₁) (energy_bits hw hf h₂)

theorem propagated_energy (w : Waves) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    energy s⁻¹ (WKB.state w s) ↔ energy t⁻¹ (WKB.state w t) := by
  have eq (z : ℝ) : inst z⁻¹ = WKB.bare 1 z := by
    funext i
    have hr := Gowdy.rate_pos (tick i) z
    have he : WKB.iter 1 (tick i/z) = Gowdy.rate (tick i) z := WKB.first _
    have hm : rate z⁻¹ (tick i) = Gowdy.rate (tick i) z := by
      unfold rate Gowdy.rate q
      rw [div_eq_mul_inv (tick i),mul_comm (tick i),mul_pow]
    simp [inst,WKB.bare,he,hm,hr]
  rw [energy_iff (V:=WKB.state w s) (fun i => WKB.physical (w i) hs),energy_iff (V:=WKB.state w t) (fun i => WKB.physical (w i) ht),
    eq,eq]
  by_cases h : s = t
  · rw [h]
  exact (WKB.bare_dynamics 0 w 1 hs ht h).1 (by norm_num)

end ModularTime.Gowdy.Dilation
