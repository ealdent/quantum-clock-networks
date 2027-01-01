import HJVolumeLimits

/-! # Volume Taylor cutoffs under finite products of constraints

At finite degree, the rightmost operator differentiates the volume
series by at most two orders. The resulting three polynomial cutoffs
are suitable inputs for the remaining operators. No continuity of an
endomorphism in the topology of pointwise convergence is required.
-/
noncomputable section
namespace ADM.Quantum.HJ.VolumeSeries
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

private theorem pow_eval (p : Wave) (z : Q) (n : ℕ) :
    ((B^n) p).val z = (volume.val z : ℂ)^n * p.val z := by
  induction n with
  | zero => rw [pow_zero, Module.End.one_apply, pow_zero, one_mul]
  | succ n ih =>
    rw [pow_succ' B, Module.End.mul_apply, B, mult_apply]
    change (volume.val z : ℂ) * ((B^n) p).val z = _
    rw [ih, pow_succ', mul_assoc]

private theorem more (t : ℂ) (p : Wave) (n : ℕ) :
    approx t p (n+1) = approx t p n + coeff t n • (B^n) p := by
  rw [approx, approx, Finset.sum_range_succ, coeff]

theorem cutoff (A : Module.End ℂ Wave) (h : br (br (br A B) B) B = 0)
    (t : ℂ) (p : Wave) (n : ℕ) :
    A (approx t p (n+2)) = approx t (A p) (n+2) +
      t • approx t (br A B p) (n+1) + (t^2/2) • approx t (br (br A B) B p) n := by
  induction n with
  | zero =>
    apply Subtype.ext
    funext z
    simp only [approx, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, pow_zero,
      Module.End.one_apply, one_smul, pow_one, map_add, map_smul, smul_zero, add_zero,
      Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, step, show (B (A p)).val z = (volume.val z:ℂ) * (A p).val z from
        mult_apply _ _ _]
    ring
  | succ n ih =>
    rw [more t p (n+2), map_add, ih, more t (A p) (n+2), more t (br A B p) (n+1),
      more t (br (br A B) B p) n]
    apply Subtype.ext
    funext z
    simp only [map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, expansion A p z h, coeff_expand, pow_eval]
    rw [← coeff_mul, ← coeff_mul, ← coeff_mul]
    ring

/-- Pointwise action of a polynomial operator on the canonical cutoffs. -/
def Graph (c : ℝ) (L L' : Module.End ℂ Wave) : Prop :=
  ∀ p z, Tendsto (fun k => (L (approx (Complex.I * (c:ℂ)) p k)).val z) atTop
    (𝓝 (phase c z * (L' p).val z))

theorem Graph.unit (c : ℝ) : Graph c 1 1 := fun p z => tendsto_wave p z _

variable {c : ℝ} {L₁ L₂ : Module.End ℂ Wave}

theorem Graph.append (g : Graph c L₁ L₂) (A : Module.End ℂ Wave)
    (h : br (br (br A B) B) B = 0) :
    Graph c (L₁ * A) (L₂ * shift (Complex.I * (c:ℂ)) A) := by
  intro p z
  let t := Complex.I * (c:ℂ)
  have u := (g (A p) z).comp (tendsto_add_atTop_nat 2)
  have v := (g (br A B p) z).comp (tendsto_add_atTop_nat 1)
  have w := g (br (br A B) B p) z
  have r := (u.add (v.const_mul t)).add (w.const_mul (t^2/2))
  apply (tendsto_add_atTop_iff_nat 2).mp
  simp only [Module.End.mul_apply, cutoff A h, shift, LinearMap.add_apply, LinearMap.smul_apply,
    map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  simp only [Function.comp_def, t] at r
  convert r using 2
  ring

theorem Graph.append_H (g : Graph c L₁ L₂) {Λ : ℝ} (h : c^2 = 16*Λ/3) (N : R) :
    Graph c (L₁ * H (Interaction.const 0) Λ N) (L₂ * deformed c 1 N) := by
  rw [← shift_eq c Λ N h]
  exact g.append _ (H_third Λ N metric.v metric.v metric.v)

theorem Graph.append_comm (g : Graph c L₁ L₂) (A : Module.End ℂ Wave) (h : br A B = 0) :
    Graph c (L₁ * A) (L₂ * A) := by
  have hz : br (0 : Module.End ℂ Wave) B = 0 := by
    apply LinearMap.ext
    intro q
    rw [br_apply, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, sub_zero]
  have e := g.append A (by rw [h, hz, hz])
  rw [shift, h, hz, smul_zero, smul_zero, add_zero, add_zero] at e
  exact e

theorem Graph.append_D (g : Graph c L₁ L₂) (X : Vec R) :
    Graph c (L₁ * D X) (L₂ * D X) := g.append_comm _ (D_volume_mult X)

theorem Graph.append_S (g : Graph c L₁ L₂) (N Lp : R) :
    Graph c (L₁ * S N Lp) (L₂ * S N Lp) := g.append_comm _ (S_volume_mult N Lp)

theorem Graph.sub {A A' : Module.End ℂ Wave} (g : Graph c L₁ L₂) (f : Graph c A A') :
    Graph c (L₁ - A) (L₂ - A') := by
  intro p z
  simpa only [LinearMap.sub_apply, Submodule.coe_sub, Pi.sub_apply, mul_sub]
    using (g p z).sub (f p z)

/-- The products converge separately, before subtraction. -/
theorem normal_product {Λ : ℝ} (h : c^2 = 16*Λ/3) (N Lp : R) :
    Graph c (H (Interaction.const 0) Λ N * H (Interaction.const 0) Λ Lp)
      (deformed c 1 N * deformed c 1 Lp) := by
  simpa only [one_mul] using ((Graph.unit c).append_H h N).append_H h Lp

theorem normal_bracket {Λ : ℝ} (h : c^2 = 16*Λ/3) (N Lp : R) :
    Graph c (br (H (Interaction.const 0) Λ N) (H (Interaction.const 0) Λ Lp))
      (Complex.I • S N Lp) := by
  have e : Graph c (br (H (Interaction.const 0) Λ N) (H (Interaction.const 0) Λ Lp))
      (br (deformed c 1 N) (deformed c 1 Lp)) :=
    (normal_product h N Lp).sub (normal_product h Lp N)
  rw [deformed_HH, one_mul] at e
  exact e

#print axioms cutoff
#print axioms Graph.unit
#print axioms Graph.append
#print axioms Graph.append_H
#print axioms Graph.append_D
#print axioms Graph.append_S
#print axioms Graph.sub
#print axioms normal_product
#print axioms normal_bracket
end ADM.Quantum.HJ.VolumeSeries
