import GraphOrder
import ADMVolumeSymbol

/-! # A local label with any prescribed top conformal variation

Every local expression is a finite syntax tree. The upper bound on its
differential order is uniform in the possibly inhomogeneous background.
-/
noncomputable section
namespace ADM.Quantum.ContactOrder
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 210000
set_option maxHeartbeats 950000

def kick (z : Q) (r : R) : Fields J := pack ((r • (g z).q,0) : Symbol.Field R)

theorem kick_project (z : Q) (r : R) : project region.flip (kick z r) = kick z r := by
  apply project_pack
  intro i j
  simp only [Pi.smul_apply, (g z).sq i j]

def response (a : L) (z : Q) (r : R) := region.velocity z a (kick z r)

def slope (z : Q) := algebraMap ℝ R (3/2) * (g z).v

theorem response_volume (z : Q) (r : R) :
    response metric.v z r = slope z * r := by
  rw [response, velocity_v, kick_project, kick, unpack_pack]
  have h := volume_conformal z 1 r
  rw [volume_contract, one_mul, mul_one, Algebra.smul_def (3/2 : ℝ)] at h
  rw [h, slope]
  ring

private theorem finite_aux (a : Density J) :
    ∃ n : ℕ, ∀ z : Q, cut n (fun r => Density.tangent z.val a (kick z r)) = 0 := by
  induction a with
  | coeff c => exact ⟨0,fun _ => rfl⟩
  | coord j =>
    refine ⟨1, fun z => ?_⟩
    rcases j with _ | ⟨i,j⟩
    · exact cut_zero 1
    · change lower (fun r => r * (g z).q i j) = 0
      simpa only [mul_comm ((g z).q i j)] using lower_linear ((g z).q i j)
  | plus a b ia ib =>
    obtain ⟨m,ha⟩ := ia
    obtain ⟨n,hb⟩ := ib
    refine ⟨max m n, fun z => ?_⟩
    change cut _ ((fun r => Density.tangent z.val a (kick z r)) +
      (fun r => Density.tangent z.val b (kick z r))) = 0
    rw [cut_add, cut_later (ha z) (le_max_left _ _), cut_later (hb z) (le_max_right _ _), add_zero]
  | times a b ia ib =>
    obtain ⟨m,ha⟩ := ia
    obtain ⟨n,hb⟩ := ib
    refine ⟨max m n, fun z => ?_⟩
    change cut _ ((fun r => Density.atField z.val b * Density.tangent z.val a (kick z r)) +
      (fun r => Density.atField z.val a * Density.tangent z.val b (kick z r))) = 0
    rw [cut_add, cut_mul, cut_mul, cut_later (ha z) (le_max_left _ _),
      cut_later (hb z) (le_max_right _ _)]
    funext r
    simp
  | spatial i a ia =>
    obtain ⟨m,ha⟩ := ia
    exact ⟨m+1, fun z => cut_drop (ha z) i⟩
  | invSqrt a ia =>
    obtain ⟨m,ha⟩ := ia
    refine ⟨m, fun z => ?_⟩
    change cut _ (fun r => Density.atField z.val (Density.slope (.invSqrt a)) *
      Density.tangent z.val a (kick z r)) = 0
    rw [cut_mul, ha]
    funext r
    simp

theorem finite (a : L) : ∃ n : ℕ, ∀ z : Q, cut n (response a z) = 0 := by
  obtain ⟨n,h⟩ := finite_aux (region.expr a)
  refine ⟨n,fun z => ?_⟩
  have e : response a z = fun r => Density.tangent z.val (region.expr a) (kick z r) := by
    funext r
    change Density.tangent z.val (region.expr a) (project region.flip (kick z r)) = _
    rw [kick_project]
  rw [e]
  exact h z

def differentiated : ℕ → L
  | 0 => metric.v
  | n+1 => region.space.d 0 (differentiated n)

theorem cut_pre (n : ℕ) (T : R → R) (b : R) :
    cut n (fun r => T (b * r)) = fun r => cut n T (b * r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cut, ih]
    funext r
    simp only [cut, lower, mul_left_comm b]

theorem response_differentiated (z : Q) (n : ℕ) :
    response (differentiated n) z = fun r => power n (slope z * r) := by
  induction n with
  | zero =>
    funext r
    exact response_volume z r
  | succ n ih =>
    funext r
    simp only [response, differentiated, Region.velocity_space, power, spatial]
    exact congrArg (chart.d 0) (congrFun ih r)

theorem top (a : L) :
    ∃ (b : L) (n : ℕ), ∀ (z : Q) (r : R),
      cut n (response b z) r = region.read z a * ((n.factorial:R)*(slope z*r)) := by
  obtain ⟨n,h⟩ := finite a
  refine ⟨differentiated n * a, n, fun z r => ?_⟩
  have e : response (differentiated n * a) z =
      (fun x => region.read z a * power n (slope z*x)) +
      (fun x => region.read z (differentiated n) * response a z x) := by
    funext x
    simp only [Pi.add_apply]
    rw [← congrFun (response_differentiated z n) x]
    simp only [response, Region.velocity_mul]
    ring
  rw [e, cut_add, cut_mul, cut_mul, cut_pre, principal, h]
  simp

#print axioms kick_project
#print axioms response_volume
#print axioms cut_pre
#print axioms finite
#print axioms response_differentiated
#print axioms top
end ADM.Quantum.ContactOrder
