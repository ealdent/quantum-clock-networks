import HJDirectional

/-! # Weak spatial averages that persist through every fixed jet test -/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 950000

structure Smearing where
  weight : ℕ → R
  mean : ℝ
  bound : ∀ k x, |eval x (weight k)| ≤ 1
  test : ∀ b : R, Tendsto (fun k => avg (b * weight k)) atTop (𝓝 (mean * avg b))

namespace Smearing

def sine : Smearing where
  weight := mode
  mean := 0
  bound k x := by rw [mode_eval]; exact Real.abs_sin_le_one _
  test b := by rw [zero_mul]; exact weak_mode b

def square : Smearing where
  weight k := mode k * mode k
  mean := 1/2
  bound k x := by
    rw [map_mul, abs_mul]
    exact mul_le_one₀ (sine.bound k x) (abs_nonneg _) (sine.bound k x)
  test := weak_square

def unit : Smearing where
  weight _ := 1
  mean := 1
  bound k x := by simp
  test b := by simp only [mul_one, one_mul]; exact tendsto_const_nhds

theorem integrated (s : Smearing) (a : L) (z : Q) :
    Tendsto (fun k => (region.calculus.value z (region.constant (s.weight k) * a) : ℂ))
      atTop (𝓝 ((s.mean:ℂ) * (region.calculus.value z a : ℂ))) := by
  have h := cast_tendsto (s.test (region.read z a))
  change Tendsto (fun k => (avg (region.read z (region.constant (s.weight k) * a)) : ℂ))
    atTop (𝓝 ((s.mean:ℂ) * (avg (region.read z a) : ℂ)))
  simp only [map_mul (region.read z), Region.read_const, mul_comm (s.weight _) (region.read z a)]
  simpa only [Complex.ofReal_mul] using h

end Smearing

/-- A finite expression made of fixed waves, sums, scalar products
and multiplication by integrals with weakly convergent spatial weights. -/
inductive Family : (ℕ → Wave) → Wave → Prop
  | fixed (p : Wave) : Family (fun _ => p) p
  | add {F G : ℕ → Wave} {p r : Wave} (h : Family F p) (g : Family G r) :
      Family (fun k => F k + G k) (p + r)
  | scale {F : ℕ → Wave} {p : Wave} (h : Family F p) (c : ℂ) :
      Family (fun k => c • F k) (c • p)
  | weight {F : ℕ → Wave} {p : Wave} (h : Family F p) (s : Smearing) (a : L) :
      Family (fun k => mult (region.constant (s.weight k) * a) (F k))
        ((s.mean:ℂ) • mult a p)

namespace Family
variable {F : ℕ → Wave} {p : Wave}

theorem limit (h : Family F p) (z : Q) :
    Tendsto (fun k => (F k).val z) atTop (𝓝 (p.val z)) := by
  induction h with
  | fixed => exact tendsto_const_nhds
  | add _ _ hf hg => exact hf.add hg
  | scale _ c hf => exact hf.const_mul c
  | weight _ s a hf =>
    simp only [mult_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    exact (s.integrated a z).mul hf

theorem diff (h : Family F p) (w : Fields J) :
    Family (fun k => directional w (F k)) (directional w p) := by
  induction h with
  | fixed => exact fixed _
  | add _ _ hf hg => simp only [map_add]; exact hf.add hg
  | scale _ c hf => simp only [map_smul]; exact hf.scale c
  | weight h s a hf =>
    simp only [directional_mult, change_weight, map_smul, smul_add]
    exact (h.weight s (region.linearChange w a)).add (hf.weight s a)

theorem jets (h : Family F p) (ws : List (Fields J)) :
    Family (fun k => jet (F k) ws) (jet p ws) := by
  induction ws with
  | nil => exact h
  | cons w _ ih => exact ih.diff w

theorem times (h : Family F p) (a : L) : Family (fun k => mult a (F k)) (mult a p) := by
  simpa only [Smearing.unit, map_one, one_mul, Complex.ofReal_one, one_smul] using
    h.weight Smearing.unit a

private theorem smear_mul (a f : R) : region.constant f * smearedVolume a =
    smearedVolume (a*f) := by
  rw [smearedVolume, smearedVolume, map_mul]
  ring

theorem fast (h : Family F p) (a : R) :
    Family (fun k => mult (tag a k) (F k)) 0 := by
  simpa only [Smearing.sine, smear_mul, tag, Complex.ofReal_zero, zero_smul] using
    h.weight Smearing.sine (smearedVolume a)

theorem twice (h : Family F p) (a : R) :
    Family (fun k => mult (smearedVolume (a * (mode k * mode k))) (F k))
      ((1/2:ℂ) • mult (smearedVolume a) p) := by
  simpa only [Smearing.square, smear_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] using h.weight Smearing.square (smearedVolume a)

#print axioms limit
#print axioms diff
#print axioms jets
#print axioms fast
#print axioms twice
end Family
end ADM.Quantum.HJ.Oscillation
