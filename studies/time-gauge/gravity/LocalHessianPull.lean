import LocalHessianCover

/-! # The positive-metric pullback for every affine self-cover of the torus

The covering condition is a transformation law on the full configuration
space, including a scalar without any wave equation or homogeneity assumption. -/
noncomputable section
namespace ADM.Quantum.LocalHessian
open TorusSpace Wheeler HJ
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value

private theorem admissible_pull (k : ℕ) (b : Point) (z : Q) :
    Admissible (fun i j => pull k b ((g z).q i j)) := by
  have h : Admissible (g z).q := admissible z
  refine ⟨fun i j => congrArg _ (h.1 i j),fun x => ?_,fun x => ?_,fun x => ?_⟩
  · rw [pull_eval]
    exact h.2.1 _
  · simpa only [minor₂,map_sub,map_mul,pull_eval] using h.2.2.1 ((k:ℝ) • x + b)
  · simpa only [det,map_sub,map_add,map_mul,pull_eval] using h.2.2.2 ((k:ℝ) • x + b)

/-- Pure composition q(x) ↦ q(kx+b), with the metric scale still removed. -/
def copyAt (k : ℕ) (b : Point) (z : Q) : Q :=
  config _ (pull k b (phi z)) (admissible_pull k b z)

theorem copyAt_val (k : ℕ) (b : Point) (z : Q) (j : J) :
    (copyAt k b z).val j = pull k b (z.val j) := by
  rcases j with _ | ⟨i,j⟩ <;> rfl

/-- Full affine pullback by the positive degree k³ cover. -/
def pullback {k : ℕ} (_hk : 0 < k) (b : Point) (z : Q) :=
  rescale (Real.log ((k:ℝ)^2)) (copyAt k b z)

theorem related_pullback {k : ℕ} (hk : 0 < k) (b : Point) (z : Q) :
    Related k b z (pullback hk b z) := by
  intro j
  rw [pullback,rescale_val,← copyAt_val]
  rcases j with _ | ⟨i,j⟩
  · rw [rank,pow_zero,one_smul]; rfl
  · simp only [stretch,LinearMap.coe_mk,AddHom.coe_mk,rank,Real.exp_log
      (show 0 < (k:ℝ)^2 by positivity)]

theorem cover_iff (F : Q → ℝ) : Cover F ↔ ∀ k : ℕ, ∀ hk : 0 < k, ∀ b z,
    F (pullback hk b z) = (k:ℝ)^3 * F z := by
  refine ⟨fun h k hk b z => h k hk b z _ (related_pullback hk b z),?_⟩
  intro h k hk b z y e
  have he : y = pullback hk b z := Subtype.ext (funext fun j =>
    (e j).trans (related_pullback hk b z j).symm)
  rw [he,h]

theorem Natural.pullback_value {a : L} (ha : Natural a) {k : ℕ} (hk : 0 < k)
    (b : Point) (z : Q) :
    v₀ (pullback hk b z) a = (k:ℝ)^3 * v₀ z a :=
  (cover_iff _).mp ha.cover k hk b z

theorem copy_value {F : Q → ℝ} (hc : Cover F) (hs : Scale F)
    {k : ℕ} (hk : 0 < k) (b : Point) (z : Q) :
    F (copyAt k b z) = (k:ℝ)^3 * F z := by
  have h := (cover_iff _).mp hc k hk b z
  rwa [pullback,hs] at h

#print axioms cover_iff
#print axioms Natural.pullback_value
#print axioms copy_value
end ADM.Quantum.LocalHessian
