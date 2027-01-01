import LocalGenerators
import ADMLocalMetric
import ADMKineticMap

/-!
# The Einstein kinetic symbol on the local density algebra

The kernel acts on arbitrary metric and scalar momenta. Differentiating
its action gives two terms, the change of the kernel and the kernel
applied to the changing momentum. Only the configuration increment is
projected onto symmetric metric variations.
-/

noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 700000

variable (z : Q) (v : Fields J)

/-- The variation passes through a finite sum of local coefficients. -/
theorem velocity_sum {ι : Type} (s : Finset ι) (f : ι → L) :
    region.velocity z (∑ i ∈ s, f i) v = ∑ i ∈ s, region.velocity z (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    apply region.unique
    simp only [map_zero]
    exact JetVariation.const _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Region.velocity_add, ih]

private theorem vel_sub (a b : L) :
    region.velocity z (a-b) v = region.velocity z a v - region.velocity z b v := by
  apply region.unique
  exact (region.jet z a v).sub (region.jet z b v)

private theorem half_read : region.read z (half L) = half R := (region.read z).commutes _

private theorem half_vel : region.velocity z (half L) v = 0 := by
  apply region.unique
  simp only [half_read]
  exact JetVariation.const _

private def readT (P : Tensor L) : Tensor R := fun i j => region.read z (P i j)
private def velT (P : Tensor L) : Tensor R := fun i j => region.velocity z (P i j) v

private theorem lower_vel (P : Tensor L) (i j : I) :
    region.velocity z (both metric.q P i j) v =
      loweredChange (g z).q (readT z P) (unpack (project region.flip v)).1 0 i j +
      both (g z).q (velT z v P) i j := by
  rw [both_act, both_act]
  simp only [loweredChange, zero_act, zero_add, act, transpose, Pi.add_apply, readT, velT,
    velocity_sum, map_sum, Region.velocity_mul, map_mul, read_q, velocity_q,
    Finset.sum_add_distrib, mul_add]
  ring

private theorem trace_vel (P : Tensor L) :
    region.velocity z (pair metric.q P) v =
      pair (unpack (project region.flip v)).1 (readT z P) + pair (g z).q (velT z v P) := by
  simp only [pair, velocity_sum, Region.velocity_mul, velocity_q, read_q, readT, velT,
    Finset.sum_add_distrib]

private theorem trace_read (P : Tensor L) :
    region.read z (pair metric.q P) = pair (g z).q (readT z P) := by
  simp only [pair, map_sum, map_mul, read_q, readT]

private theorem K_read (P : Tensor L) (i j : I) :
    region.read z (Symbol.K metric P i j) = Symbol.K (g z) (readT z P) i j := by
  simp only [Symbol.K, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul,
    half_read, trace_read, read_q, both, map_sum, readT]

private theorem K_vel (P : Tensor L) (i j : I) :
    region.velocity z (Symbol.K metric P i j) v =
      Symbol.dK (g z) (unpack (project region.flip v)).1 (readT z P) i j +
      Symbol.K (g z) (velT z v P) i j := by
  simp only [Symbol.K, Symbol.dK, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    vel_sub, lower_vel, Region.velocity_mul, map_mul, half_read, half_vel, trace_read,
    trace_vel, velocity_q, read_q]
  ring

private def localA (N : R) (p : J → L) : J → L :=
  pack (Symbol.A metric (region.constant N) (unpack p))

private theorem A_read (N : R) (p : J → L) :
    region.atPoint z (localA N p) =
      pack (Symbol.A (g z) N (unpack (region.atPoint z p))) := by
  funext k
  rcases k with _ | ⟨i,j⟩
  · change region.read z (Symbol.A metric (region.constant N) (unpack p)).2 =
      (Symbol.A (g z) N (unpack (region.atPoint z p))).2
    simp only [Symbol.A_eq, map_mul, Region.read_const, half_read, read_w]
    rfl
  · change region.read z ((Symbol.A metric (region.constant N) (unpack p)).1 i j) =
      (Symbol.A (g z) N (unpack (region.atPoint z p))).1 i j
    simp only [Symbol.A_eq, Pi.smul_apply, smul_eq_mul, map_mul, Region.read_const,
      read_w, K_read]
    rfl

private theorem A_vel (N : R) (p : J → L) :
    region.fieldD z (localA N p) v =
      pack (Symbol.dA (g z) N (unpack (project region.flip v)) (unpack (region.atPoint z p))) +
      pack (Symbol.A (g z) N (unpack (region.fieldD z p v))) := by
  funext k
  rcases k with _ | ⟨i,j⟩
  · change region.velocity z (Symbol.A metric (region.constant N) (unpack p)).2 v =
      (Symbol.dA (g z) N (unpack (project region.flip v)) (unpack (region.atPoint z p))).2 +
      (Symbol.A (g z) N (unpack (region.fieldD z p v))).2
    simp only [Symbol.A_eq, Symbol.dA, Region.velocity_mul, Region.velocity_const,
      map_mul, Region.read_const, half_vel, half_read, read_w, velocity_w, zero_mul,
      mul_zero, zero_add]
    rfl
  · change region.velocity z ((Symbol.A metric (region.constant N) (unpack p)).1 i j) v =
      (Symbol.dA (g z) N (unpack (project region.flip v)) (unpack (region.atPoint z p))).1 i j +
      (Symbol.A (g z) N (unpack (region.fieldD z p v))).1 i j
    simp only [Symbol.A_eq, Symbol.dA, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Region.velocity_mul, Region.velocity_const, map_mul, Region.read_const,
      read_w, velocity_w, zero_mul, zero_add, K_read, K_vel, mul_add, ← add_assoc]
    rfl

private def kineticLinear (N : R) (z : Q) : Module.End ℝ (Fields J) :=
  packLinear.comp (((Symbol.ALinear (g z) N).restrictScalars ℝ).comp unpackLinear)

private theorem kinetic_eval (N : R) (p : Fields J) :
    kineticLinear N z p = pack (Symbol.A (g z) N (unpack p)) := rfl

/-- The symbol of the Hamiltonian constraint, including scalar kinetic energy. -/
def kernel (N : R) : region.Kernel where
  act := localA N
  A := kineticLinear N
  dA y h p := pack (Symbol.dA (g y) N (unpack (project region.flip h)) (unpack p))
  sym y p r := by
    rw [pairing_unpack, pairing_unpack, kinetic_eval, kinetic_eval, unpack_pack, unpack_pack]
    exact Symbol.A_test (g y) integral N (unpack p) (unpack r)
  read y p := A_read y N p
  diff y p h := A_vel y h N p

@[simp] theorem kernel_A (N : R) (z : Q) (p : Fields J) :
    (kernel N).A z p = pack (Symbol.A (g z) N (unpack p)) := rfl

@[simp] theorem kernel_dA (N : R) (z : Q) (v p : Fields J) :
    (kernel N).dA z v p =
      pack (Symbol.dA (g z) N (unpack (project region.flip v)) (unpack p)) := rfl

theorem kernel_pairing (N : R) (z : Q) (p r : Fields J) :
    Wheeler.pairing p ((kernel N).A z r) =
      Symbol.test integral (unpack p) (Symbol.A (g z) N (unpack r)) := by
  rw [pairing_unpack, kernel_A, unpack_pack]

#print axioms velocity_sum
#print axioms kernel
#print axioms kernel_A
#print axioms kernel_dA
#print axioms kernel_pairing
end ADM.Quantum
