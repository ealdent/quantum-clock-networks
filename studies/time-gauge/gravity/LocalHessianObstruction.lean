import LocalHessianPolynomial

/-! # The flat standing-wave obstruction

The hypotheses concern an actual action on smooth positive configurations.
No covariance of its Hessian or of individual Fourier coefficients is
postulated. Taking two amplitude derivatives of the action identities
supplies the required cubic homogeneity on the full positive lattice. -/
noncomputable section
namespace ADM.Quantum.LocalHessian
open TorusSpace Wheeler HJ
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value

def pullFields (k : ℕ) (b : Point) (v : Fields J) : Fields J :=
  fun j => pull k b (v j)

theorem pull_profile (k : ℕ) (b : Point) (A : J → ℝ) (f : R) :
    pullFields k b (profile A f) = profile A (pull k b f) :=
  funext fun j => map_smul (pull k b) (A j) f

private theorem pull_flat (k : ℕ) (b : Point) (j : J) :
    pull k b ((flat 0).val j) = (flat 0).val j := by
  change pull k b (pack (delta,0) j) = pack (delta,0) j
  rcases j with _ | ⟨i,j⟩
  · exact map_zero _
  change pull k b (if i = j then 1 else 0) = if i = j then 1 else 0
  split <;> rfl

private theorem pull_project (k : ℕ) (b : Point) (v : Fields J) (j : J) :
    project region.flip (pullFields k b v) j = pull k b (project region.flip v j) := by
  simp only [project,LinearMap.coe_mk,AddHom.coe_mk,pullFields,map_smul,map_add]

theorem related_lines {k : ℕ} (hk : 0 < k) (b : Point) (v : Fields J) :
    ∀ᶠ t in 𝓝 (0:ℝ), Related k b (region.move (flat 0) v t)
      (rescale (Real.log ((k:ℝ)^2)) (region.move (flat 0) (pullFields k b v) t)) := by
  filter_upwards [region.near _ (flat 0).property v,
    region.near _ (flat 0).property (pullFields k b v)] with t ht hu
  intro j
  have e : (region.move (flat 0) (pullFields k b v) t).val j =
      pull k b ((region.move (flat 0) v t).val j) := by
    simp only [Region.move,dif_pos ht,dif_pos hu,Pi.add_apply,Pi.smul_apply,
      map_add,map_smul,pull_flat,pull_project]
  rw [rescale_val,← e]
  rcases j with _ | ⟨i,j⟩
  · rw [rank,pow_zero,one_smul]; rfl
  · simp only [stretch,LinearMap.coe_mk,AddHom.coe_mk,rank,Real.exp_log
      (show 0 < (k:ℝ)^2 by positivity)]

variable {F : Q → ℝ} {B : Module.End ℝ (Fields J)}

theorem ray_cover (hc : Cover F) (hs : Scale F) {k : ℕ} (hk : 0 < k)
    (b : Point) (v : Fields J) :
    ray F (pullFields k b v) =ᶠ[𝓝 (0:ℝ)] (fun t => (k:ℝ)^3 * ray F v t) := by
  filter_upwards [related_lines hk b v] with t ht
  have e := hc k hk b _ _ ht
  rw [hs] at e
  exact e

theorem response_cover (h : HasLocal F B) (hc : Cover F) (hs : Scale F)
    {k : ℕ} (hk : 0 < k) (b : Point) (v : Fields J) :
    response B (pullFields k b v) = (k:ℝ)^3 * response B v := by
  have e := (ray_cover hc hs hk b v).deriv.deriv_eq
  rw [deriv_const_mul_field',deriv_const_mul_field,(h.second _).deriv,(h.second _).deriv] at e
  exact e

theorem standing_zero (h : HasLocal F B) (hc : Cover F) (hs : Scale F)
    {p : Lattice} (hp : p ≠ 0) (A : J → ℝ) (r : ℝ) :
    response B (profile A (sine p r)) = 0 := by
  obtain ⟨P,hP⟩ := trace_polynomial h.rows A p r
  obtain ⟨b,hb⟩ := quarter hp
  have e := cubic_zero P (2 * response B (profile A (sine p r))) (by
    intro k hk
    have h₁ := response_cover h hc hs hk 0 (profile A (sine p r))
    have h₂ := response_cover h hc hs hk b (profile A (sine p r))
    rw [pull_profile] at h₁
    rw [pull_profile,hb] at h₂
    rw [← hP,S,C,h₁,h₂]
    ring)
  linarith

theorem standing_both (h : HasLocal F B) (hc : Cover F) (hs : Scale F)
    {p : Lattice} (hp : p ≠ 0) (A : J → ℝ) (r : ℝ) {k : ℕ} (hk : 0 < k) :
    response B (profile A (S p r k)) = 0 ∧ response B (profile A (C p r k)) = 0 := by
  obtain ⟨b,hb⟩ := quarter hp
  have ht (d : Point) := response_cover h hc hs hk d (profile A (sine p r))
  simp_rw [standing_zero h hc hs hp,mul_zero,pull_profile] at ht
  exact ⟨ht 0,by simpa only [hb,C] using ht b⟩

theorem standing_second (h : HasLocal F B) (hc : Cover F) (hs : Scale F)
    {p : Lattice} (hp : p ≠ 0) (A : J → ℝ) (r : ℝ) :
    HasDerivAt (deriv (ray F (profile A (sine p r)))) 0 0 := by
  have he := h.second (profile A (sine p r))
  rw [← response,standing_zero h hc hs hp] at he
  exact he

theorem local_density_zero {a : L} (hn : Natural a) (hs : scaleAt (ofLabel a) = 0)
    {p : Lattice} (hp : p ≠ 0) (A : J → ℝ) (r : ℝ) :
    response (region.hess (flat 0) a) (profile A (sine p r)) = 0 :=
  standing_zero (local_label a) hn.cover (scale_of_zero hs) hp A r

#print axioms related_lines
#print axioms response_cover
#print axioms standing_zero
#print axioms standing_both
#print axioms standing_second
#print axioms local_density_zero
end ADM.Quantum.LocalHessian
