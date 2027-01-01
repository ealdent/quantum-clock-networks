import GroundCubicBase

/-! # Isolating the cubic source in a ground series

At the zeroth insertion index the specialization ideal disappears. In the
resulting finite spectrum, the grades two and three are separated from all
powers of grade at least four. -/
noncomputable section
namespace ADM.Quantum.Response.Order.Family
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000
variable {B : Theory}

variable {n : ℤ} {p q : E}

theorem Small.at_zero (h : Small (ground B) n p) :
    Spectrum (-1/3) (fun i => n ≤ i) (fun t => view (sweep (ground B).base t p) 0) := by
  induction h with
  | @discard v a =>
    have e (t : ℝ) : view (sweep (ground B).base t v) 0 = 0 := by
      change forget (sweep (ground B).base t v 0) = 0
      rw [(ground_null_iff B _).mp ((ground B).sweep_null t _ a),map_zero]
    simp only [e]
    exact Spectrum.zero
  | term d g =>
    simp only [g.eigen _,map_smul,Pi.smul_apply]
    exact Spectrum.term _ d
  | add _ _ u v =>
    simp only [map_add,Pi.add_apply]
    exact u.add v

private theorem isolate {a b c d e f : Values}
    (h : Spectrum (-1/3) (fun i => 4 ≤ i) (fun t =>
      amp 2 t • a + amp 3 t • b + amp 4 t • c + amp 6 t • d -
        amp 2 t • e - amp 3 t • f)) :
    a = e ∧ b = f := by
  have high : Spectrum (-1/3) (fun i => 4 ≤ i)
      (fun t => amp 4 t • (-c) + amp 6 t • (-d)) :=
    (Spectrum.term _ (j := 4) le_rfl).add (Spectrum.term _ (j := 6) (by norm_num))
  have low : Spectrum (-1/3) (fun i => 4 ≤ i)
      (fun t => amp 2 t • (a-e) + amp 3 t • (b-f)) := by
    convert h.add high using 1
    funext t
    module
  have even : Spectrum (-1/3) (fun i => 3 ≤ i) (fun t => amp 2 t • (a-e)) := by
    have odd : Spectrum (-1/3) (fun i => 3 ≤ i)
        (fun t => amp 3 t • (-(b-f))) := Spectrum.term _ le_rfl
    convert (low.mono (Q' := fun i => 3 ≤ i) (by intros; omega)).add odd using 1
    funext t
    module
  have eq := gap (by norm_num : (2:ℤ) < 3) even
  rw [eq] at low
  simp only [smul_zero,zero_add] at low
  exact ⟨sub_eq_zero.mp eq,sub_eq_zero.mp (gap (by norm_num : (3:ℤ) < 4) low)⟩

/-- Any such two-block reduction has the same third coefficient at index zero. -/
theorem grade_three_source (u : Block (ground B) 2 p) (v : Block (ground B) 3 q)
    (h : Small (ground B) 4 (U[B] (constantWave seed) - p - q)) :
    q 0 = ((B.b:ℂ)/6) • cubicWave := by
  have l : readout (leading B) 1 (constantWave seed) = 0 := by
    funext i z
    change (limitNormal B.c B.m (1*sigma z) seed).val z = 0
    rw [vacuum,w_zero]
  have a := h.at_zero
  simp only [map_sub,expanded B 1 (ground_pure B seed_joint).block.eigen,
    u.eigen _,v.eigen _,map_smul,l,smul_zero,zero_add,Pi.sub_apply,Pi.add_apply,
    Pi.smul_apply] at a
  have r := (isolate a).2
  rw [cubic_source] at r
  exact forget_inj r.symm

#print axioms Small.at_zero
#print axioms grade_three_source

end ADM.Quantum.Response.Order.Family
