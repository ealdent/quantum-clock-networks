import GowdyDefectTransfer

/-! # Uniform high-frequency estimates on compact positive-time sets -/
noncomputable section
namespace ADM.Gowdy.Defect
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 215000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 1250000
set_option maxRecDepth 2300


variable (A : ℝ) {z : Point}

theorem Bdd.congr {f g : Sample → ℝ} (hf : Bdd z f)
    (he : ∀ᶠ x in near z, f x = g x) : Bdd z g := by
  obtain ⟨C,h⟩ := hf
  exact ⟨C,(h.and he).mono fun _ h => by rw [← h.2]; exact h.1⟩

theorem Bdd.const (z : Point) (C : ℝ) : Bdd z (fun _ => C) :=
  ⟨|C|,Eventually.of_forall fun _ => le_rfl⟩

theorem raw_bounds (hz : 0 < z.1) :
    Bdd z (fun x => (raw x).a) ∧ Bdd z (fun x => (raw x).b) := by
  obtain ⟨ha,hb,_⟩ := entries hz
  have ht := Bdd.of_limit ((at_time z).sqrt.inv₀ (Real.sqrt_pos.mpr hz).ne')
  constructor
  · refine ((ha.add (Bdd.of_limit (hb.div_k.div_const 2))).mul ht).congr
      (Eventually.of_forall fun x => ?_)
    simp only [raw,UV.raw,UV.physical,step,Real.sqrt_one]
    ring
  refine (hb.mul ht).congr (Eventually.of_forall fun x => ?_)
  simp only [raw,UV.raw,UV.physical,step,Real.sqrt_one]
  ring

theorem coord_bounds (hz : 0 < z.1) :
    Bdd z (fun x => κ x * (high A x.1).c.q x.2.1) ∧
    Bdd z (fun x => κ x * (high A x.1).s.q x.2.1) ∧
    Bdd z (fun x => (high A x.1).c.p x.2.1) ∧
    Bdd z (fun x => (high A x.1).s.p x.2.1) := by
  obtain ⟨ha,hb⟩ := raw_bounds hz
  have hx := ((Bdd.const z (-A)).mul hb).congr
    ((positive hz).mono fun x ht => (actions A x ht).1.symm)
  have hy := ((Bdd.const z A).mul ha).congr
    ((positive hz).mono fun x ht => (actions A x ht).2.1.symm)
  have ht := Bdd.of_limit (at_time z)
  refine ⟨hx,hy,?_,?_⟩
  · refine ((Bdd.of_limit (first_zero A hz)).add (ht.mul hy).neg).congr
      (Eventually.of_forall fun x => ?_)
    unfold e₁
    ring
  refine ((Bdd.of_limit (second_zero A hz)).add (ht.mul hx)).congr
    (Eventually.of_forall fun x => ?_)
  unfold e₂
  ring

theorem sin_bound (z : Point) : Bdd z (fun x => Real.sin (κ x*x.2.2)) :=
  ⟨1,Eventually.of_forall fun _ => Real.abs_sin_le_one _⟩

theorem cos_bound (z : Point) : Bdd z (fun x => Real.cos (κ x*x.2.2)) :=
  ⟨1,Eventually.of_forall fun _ => Real.abs_cos_le_one _⟩

theorem high_bounds (hz : 0 < z.1) :
    Bdd z (fun x => κ x * (high A x.1).q x.2) ∧
    Bdd z (fun x => (high A x.1).p x.2) ∧
    Bdd z (fun x => (high A x.1).u x.2) ∧
    Bdd z (fun x => (high A x.1).v x.2 / κ x) := by
  obtain ⟨ha,hb,hc,hd⟩ := coord_bounds A hz
  have hs := sin_bound z
  have ht := cos_bound z
  refine ⟨?_,(hc.mul ht).add (hd.mul hs),?_,?_⟩
  · refine ((ha.mul ht).add (hb.mul hs)).congr (Eventually.of_forall fun x => ?_)
    unfold Pair.q Mode.shape κ
    ring
  · refine ((hb.mul ht).add (ha.mul hs).neg).congr (Eventually.of_forall fun x => ?_)
    unfold Pair.u Mode.gradient κ
    ring
  refine ((hd.mul ht).add (hc.mul hs).neg).congr (Eventually.of_forall fun x => ?_)
  unfold Pair.v Mode.momentGradient κ
  rw [mul_div_cancel_left₀ _ (K_pos _).ne']
  ring

theorem q_zero (hz : 0 < z.1) :
    Tendsto (fun x : Sample => (high A x.1).q x.2) (near z) (𝓝 0) := by
  refine (high_bounds A hz).1.div_k.congr fun x => ?_
  exact mul_div_cancel_left₀ _ (K_pos _).ne'

theorem null_zero (hz : 0 < z.1) :
    Tendsto (fun x : Sample => (high A x.1).p x.2 + x.2.1 * (high A x.1).u x.2)
      (near z) (𝓝 0) := by
  have h := ((cos_bound z).times_zero (first_zero A hz)).add
    ((sin_bound z).times_zero (second_zero A hz))
  rw [add_zero] at h
  refine h.congr fun x => ?_
  unfold e₁ e₂ Pair.p Pair.u Mode.moment Mode.gradient κ
  ring

#print axioms high_bounds
#print axioms q_zero
#print axioms null_zero

end ADM.Gowdy.Defect
