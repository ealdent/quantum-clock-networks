import DustGenerators

/-! # Evaluation and linearity of the spatial generators

On a single application the shift vector can be evaluated at the
configuration. This step is used only after taking the commutator.
-/
noncomputable section
namespace ADM.Quantum.Dust
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 750000

theorem shift_wave (s : region.calculus.Shift) (z : Q) (a b : Poly L) :
    (Complex.I • Calculus.D s (Domain.wave region.calculus.value a b)).val z =
      (region.calculus.pair (region.calculus.grad z a) (s.X z) : ℂ) +
      Complex.I * region.calculus.pair (region.calculus.grad z b) (s.X z) := by
  rw [Calculus.D_wave, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  change Domain.amp _ _ _ z = _
  rw [Domain.amp, region.calculus.delta_value z s.S (s.X z) (s.value z),
    region.calculus.delta_value z s.S (s.X z) (s.value z)]

theorem shift_at (s : region.calculus.Shift) (z : Q) (X : Vec R) (ψ : Wave)
    (h : s.X z = (tangent X).X z) :
    (Complex.I • Calculus.D s ψ).val z = (spatial X ψ).val z := by
  obtain ⟨a,b,rfl⟩ := Domain.cases _ ψ
  rw [spatial_apply, D, shift_wave, shift_wave, h]

private theorem vector_add (z : Q) (X Y : Vec R) :
    Symbol.v (g z) (phi z) (X + Y) =
      Symbol.v (g z) (phi z) X + Symbol.v (g z) (phi z) Y := by
  apply Prod.ext
  · funext i j
    simp only [Symbol.v, Prod.fst_add, Pi.add_apply, lie, map_add, add_mul, mul_add,
      Finset.sum_add_distrib]
    abel
  · simp only [Symbol.v, Prod.snd_add, Electric.Chart.dir, Pi.add_apply,
      add_mul, Finset.sum_add_distrib]

private theorem tangent_add (z : Q) (X Y : Vec R) :
    (tangent (X + Y)).X z = (tangent X).X z + (tangent Y).X z := by
  rw [tangent_X, tangent_X, tangent_X, vector_add]
  exact map_add packLinear _ _

theorem spatial_add (X Y : Vec R) : spatial (X + Y) = spatial X + spatial Y := by
  apply LinearMap.ext
  intro ψ
  apply Subtype.ext
  funext z
  obtain ⟨a,b,rfl⟩ := Domain.cases _ ψ
  rw [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply]
  simp only [spatial_apply, D, shift_wave, tangent_add, map_add, Complex.ofReal_add]
  ring

theorem local_shift_at (a b : L) (ψ : Wave) (z : Q) :
    (Complex.I • Calculus.D (localShift a b) ψ).val z =
      (spatial ((g z).metricShift (region.read z a) (region.read z b)) ψ).val z := by
  apply shift_at
  rw [localShift_X, deform_X, tangent_X]

private theorem wedge_factor {S : Type} [CommRing S] [Algebra ℝ S] (c : Chart S) (f T w : S) :
    Metric.wedge c (f*w) (T*w) = (w*w) • Metric.wedge c f T := by
  funext i
  simp only [Metric.wedge, grad_mul, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

theorem common_shift_at (T f : R) (w : L) (ψ : Wave) (z : Q) :
    (Complex.I • Calculus.D (localShift (region.constant f * w) (region.constant T * w)) ψ).val z =
      (spatial (region.read z (w*w) • (g z).metricShift f T) ψ).val z := by
  rw [local_shift_at, map_mul, map_mul, map_mul, Region.read_const, Region.read_const,
    Metric.metricShift, wedge_factor, apply_mul, Metric.metricShift]

#print axioms shift_at
#print axioms spatial_add
#print axioms local_shift_at
#print axioms common_shift_at
end ADM.Quantum.Dust
