import AntisymScale

/-! # Pushforward of metric, matter and shift variations under the endpoint dilation -/
noncomputable section
namespace ADM.Quantum.Response.Antisym
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "Sh" => region.calculus.Shift
local notation "v₀" => region.calculus.value

/-- A constant spatial amplitude and a constant metric or scalar dilation
pass through the Lie derivative, including all derivatives of the shift. -/
theorem tangent_scale (z : Q) (X : Vec R) (t d : ℝ) :
    (tangent (d • X)).X (path z t) = d • jac t ((tangent X).X z) := by
  rw [tangent_X,tangent_X]
  funext j
  rcases j with _ | ⟨i,j⟩
  · change chart.dir (d • X) (phi (path z t)) = d • Real.exp (-t) • chart.dir X (phi z)
    simp only [path_phi,Electric.Chart.dir,Pi.smul_apply,Derivation.map_smul,
      smul_mul_assoc,mul_smul_comm,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_comm (Real.exp _) d]
  · change ADM.lie chart (d • X) (g (path z t)).q i j =
      d • Real.exp (4/3*t) • ADM.lie chart X (g z).q i j
    simp only [path_q,ADM.lie,Pi.smul_apply,Derivation.map_smul,
      smul_mul_assoc,mul_smul_comm,Finset.smul_sum,smul_add]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_comm (Real.exp _) d]

theorem shift_scale (z : Q) (r s : R) (t : ℝ) :
    (Half.shiftBy metric.w r s).X (path z t) =
      Real.exp (-10/3*t) • jac t ((Half.shiftBy metric.w r s).X z) := by
  rw [shift_x,shift_x,actual_path,tangent_scale]

theorem shift_pull (S : Sh) (t d : ℝ)
    (h : ∀ z, S.X (path z t) = d • jac t (S.X z)) (z : Q) (a : L) :
    v₀ (path z t) (S.S a) = d * v₀ z (S.S (pull t a)) := by
  rw [S.value,S.value,h]
  change pairing _ _ = d * pairing (region.mom z (pull t a)) _
  rw [pull_mom,jac_pair,map_smul,smul_eq_mul]
  rfl

theorem shift_poly (S : Sh) (t d : ℝ)
    (h : ∀ z, S.X (path z t) = d • jac t (S.X z)) (z : Q) (p : Poly L) :
    Poly.ev (v₀ (path z t)) (Poly.delta S.S p) =
      d * Poly.ev (v₀ z) (Poly.delta S.S (labels t p)) := by
  induction p with
  | lit => simp only [labels,Poly.ev_delta_lit,mul_zero]
  | atom => exact shift_pull S t d h z _
  | add _ _ h k => rw [labels,Poly.ev_delta_add,Poly.ev_delta_add,h,k,mul_add]
  | mul _ _ h k =>
    rw [labels,Poly.ev_delta_mul,Poly.ev_delta_mul,labels_ev,labels_ev,h,k]
    ring

theorem shift_pre (S : Sh) (t d : ℝ)
    (h : ∀ z, S.X (path z t) = d • jac t (S.X z)) (p : Wave) :
    pre t (Calculus.D S p) = (d:ℂ) • Calculus.D S (pre t p) := by
  obtain ⟨a,b,rfl⟩ := Domain.cases _ p
  apply Subtype.ext
  funext z
  rw [pre_at,pre_wave,Calculus.D_wave,Calculus.D_wave]
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,
    smul_eq_mul,Domain.wave,Domain.amp,shift_poly S t d h,Complex.ofReal_mul]
  ring

theorem shift_pullback (S : Sh) (t d : ℝ)
    (h : ∀ z, S.X (path z t) = d • jac t (S.X z)) :
    conj t (Calculus.D S) = (d:ℂ) • Calculus.D S := by
  apply LinearMap.ext
  intro p
  have e : pre t (pre (-t) p) = p := LinearMap.congr_fun (pre_inverse t) p
  change pre t (Calculus.D S (pre (-t) p)) = _
  rw [shift_pre S t d h,e]
  rfl

#print axioms tangent_scale
#print axioms shift_scale
#print axioms shift_pull
#print axioms shift_poly
#print axioms shift_pre
#print axioms shift_pullback
end ADM.Quantum.Response.Antisym
