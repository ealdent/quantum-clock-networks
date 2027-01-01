import TorusCanonicalResonant

/-! # Independent finite canonical operations from auxiliary single-site arcs. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}


/-- A single pair, with exact spectator identities. -/
def Act (i : Site) (d t : ℝ) : Prop :=
  ∃ U : Motion, Admissible U ∧ Row U i (sendA d t) (sendB d t) ∧
    ∀ j, (∀ u : Bool, j ≠ .inr (i,u)) → Leaves U j

theorem Act.mul {d f t r : ℝ} (h : Act i d t) (g : Act i f r) :
    Act i (exp (-r)*d+f*exp t) (t+r) := by
  obtain ⟨U,hu,ha,hb⟩ := h
  obtain ⟨V,hv,he,hf⟩ := g
  exact ⟨U.trans V,hu.thenDo hv,send_mul ha he hu,fun j hj => (hb j hj).thenDo (hf j hj) hu⟩

theorem Act.inv {d t : ℝ} (h : Act i d t) : Act i (-d) (-t) := by
  obtain ⟨U,hu,ha,hb⟩ := h
  exact ⟨U.symm,hu.inv,send_inv ha hu,fun j hj => (hb j hj).inv hu⟩

theorem resonant_act (i : Site) {k t : ℝ} (hk : k ≠ 0)
    (hs : Real.sin (waveAngle k t) = 0) (hc : Real.cos (waveAngle k t) = 1) :
    Act i ((1-exp (-t))/k) t :=
  ⟨_,solo_good i k t,resonant_row i hk t hs hc,fun _ hj => solo_leaves i k t hj⟩

theorem launch_pos (i : Site) {d : ℝ} (hd : 0 < d) : Act i d 0 := by
  obtain ⟨k,t,hk,h₁,h₂,h₃⟩ := resonance hd
  have l := resonant_act i hk (t := t)
    (by rw [h₁, Real.sin_two_pi]) (by rw [h₁, Real.cos_two_pi])
  have r := resonant_act i (k := 2*k) (t := t) (mul_ne_zero (by norm_num) hk)
    (by simp [h₂,Real.sin_add]) (by simp [h₂,Real.cos_add])
  have h := l.mul r.inv
  rw [neg_neg,add_neg_cancel] at h
  convert h using 1
  rw [h₃,Real.exp_neg]
  have hx := (Real.exp_pos t).ne'
  field_simp
  ring

theorem launch (i : Site) (d : ℝ) : Act i d 0 := by
  rcases lt_trichotomy d 0 with h|rfl|h
  · simpa only [neg_zero,neg_neg] using (launch_pos i (neg_pos.mpr h)).inv
  · simpa using (launch_pos i (show 0 < (1:ℝ) by norm_num)).mul
      (launch_pos i (show 0 < (1:ℝ) by norm_num)).inv
  exact launch_pos i h

theorem act (i : Site) (d t : ℝ) : Act i d t := by
  by_cases h : t = 0
  · rw [h]; exact launch ..
  have hn : 1-exp (-t) ≠ 0 := sub_ne_zero.mpr (by
    intro hh
    exact h (neg_eq_zero.mp (Real.exp_injective (by rw [hh.symm,Real.exp_zero]))))
  let k := 2*Real.pi/(1-exp (-t))
  have hk : k ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') hn
  have hθ : waveAngle k t = 2*Real.pi := div_mul_cancel₀ _ hn
  have g := resonant_act i hk (t := t)
    (by rw [hθ,Real.sin_two_pi]) (by rw [hθ,Real.cos_two_pi])
  have ha := g.mul (launch i ((d - (1-exp (-t))/k)/exp t))
  rw [neg_zero,Real.exp_zero,one_mul,div_mul_cancel₀ _ (Real.exp_pos t).ne',
    add_sub_cancel,add_zero] at ha
  exact ha

#print axioms Act.mul
#print axioms Act.inv
#print axioms resonant_act
#print axioms launch_pos
#print axioms launch
#print axioms act

end ADM.Quantum.Osgood.Quadratic.Canonical
