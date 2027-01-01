import HJWaveJets

/-! # Testing convergence on the computed wave, beyond its phase

The test is a genuine second variation. The nonlinear terms in the
exponential do not regularize it. All but one summand vanish at the
flat background after two derivatives.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler Gradient Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1000000

private def sampleWave (z : Q) : Wave →ₗ[ℂ] ℂ where
  toFun a := a.val z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Jet.wave_sum {ι : Type} (s : Finset ι) (F : ι → Wave) (v w : Fields J) (d : ι → ℂ)
    (h : ∀ i ∈ s, Jet (F i).val v w 0 (d i)) :
    Jet (∑ i ∈ s, F i : Wave).val v w 0 (∑ i ∈ s, d i) := by
  have he : (∑ i ∈ s, F i : Wave).val = fun z => ∑ i ∈ s, (F i).val z := by
    funext z
    change sampleWave z (∑ i ∈ s, F i) = _
    rw [map_sum]
    rfl
  rw [he]
  simpa only [sum_const_zero] using Jet.sum s (fun i => (F i).val) (fun _ => 0) d h

def b0 (n : ℕ) : ℂ := if n = 0 then 1 else 0
def waveTest (c : ℝ) (k : ℕ) : ℕ → ℂ
  | 0 => 0
  | n+1 => Complex.I * (modeCoeff c k n : ℂ)

namespace Mode
variable {k : ℕ} (m : Mode k) (c : ℝ) (hc : c ≠ 0)

variable (w : Fields J)

include hc in
theorem factor (i : ℕ) :
    Jet (fun z => ((correction c i).val z : ℂ)) m.v w 0 (modeCoeff c k i * region.calculus.pair m.p w : ℝ) := by
  have h := Jet.local_jet _ (correction_zero c i) (stationary c i) m.v w
  rw [m.eigenvalue c hc, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  exact h

include hc in
theorem term (i j : ℕ)
    (h : Jet (amplitude c j).val m.v w (b0 j) (waveTest c k j * (region.calculus.pair m.p w:ℂ))) :
    Jet ((((i:ℂ)+1) • M (correction c i) (amplitude c j) : Wave).val)
      m.v w 0 (((i:ℂ)+1) * (((modeCoeff c k i:ℂ) * (region.calculus.pair m.p w:ℂ)) * b0 j)) := by
  have a := ((m.factor c hc w i).mul h).scale ((i:ℂ)+1)
  simp only [zero_mul, mul_zero, add_zero, Complex.ofReal_mul] at a
  have e : (M (correction c i) (amplitude c j)).val =
      fun z => ((correction c i).val z : ℂ) * (amplitude c j).val z :=
    funext (M_apply _ _)
  rw [Submodule.coe_smul_of_tower, e]
  exact a

include hc in
theorem all_tests (n : ℕ) :
    Jet (amplitude c n).val m.v w (b0 n) (waveTest c k n * (region.calculus.pair m.p w:ℂ)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [amplitude_zero, show seed.val = fun _ => 1 from funext seed_apply]
      rw [waveTest, zero_mul]
      exact Jet.const 1 m.v w
    | succ n =>
      let F (i : ℕ × ℕ) := ((i.1:ℂ)+1) • M (correction c i.1) (amplitude c i.2)
      let d (i : ℕ × ℕ) := ((i.1:ℂ)+1) * (((modeCoeff c k i.1 : ℂ) * (region.calculus.pair m.p w:ℂ)) * b0 i.2)
      have hF : Jet (∑ i ∈ antidiagonal n, F i : Wave).val m.v w 0
          (∑ i ∈ antidiagonal n, d i) := by
        refine Jet.wave_sum _ F _ _ d fun i hi => ?_
        have he := mem_antidiagonal.mp hi
        exact m.term c hc w i.1 i.2 (ih i.2 (by omega))
      have hd : (∑ i ∈ antidiagonal n, d i) = ((n:ℂ)+1) * ((modeCoeff c k n:ℂ) * (region.calculus.pair m.p w:ℂ)) := by
        rw [sum_eq_single (n,0)]
        · simp [d, b0]
        · rintro ⟨i,j⟩ hj hne
          have e : i+j = n := mem_antidiagonal.mp hj
          have h₀ : j ≠ 0 := by intro hz; apply hne; exact Prod.ext (by omega) hz
          simp only [d, b0, if_neg h₀, mul_zero]
        · simp
      rw [hd] at hF
      have hstep : ((n:ℂ)+1) • amplitude c (n+1) =
          Complex.I • (∑ i ∈ antidiagonal n, F i) := HJExp.wave_step M seed (correction c) n
      have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have h := hF.scale (((n:ℂ)+1)⁻¹ * Complex.I)
      rw [mul_zero, mul_assoc, mul_left_comm, inv_mul_cancel_left₀ hn] at h
      rw [← inv_smul_smul₀ hn (amplitude c (n+1)), hstep, smul_smul]
      rw [waveTest, mul_assoc Complex.I]
      exact h

include hc in
theorem wave_jet (n : ℕ) :
    Jet (amplitude c n).val m.v m.test (b0 n) (waveTest c k n) := by
  simpa only [m.normalized, Complex.ofReal_one, mul_one] using m.all_tests c hc m.test n

theorem wave_second (hc : c ≠ 0) (n : ℕ) :
    secondAt (amplitude c (n+1)).val m.v m.test = Complex.I * (modeCoeff c k n : ℂ) :=
  (m.wave_jet c hc (n+1)).second_value

#print axioms factor
#print axioms term
#print axioms all_tests
#print axioms wave_jet
#print axioms wave_second
end Mode
end ADM.Quantum.HJ
