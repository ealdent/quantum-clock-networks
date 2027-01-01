import LocalHessianConnection
import LocalHessianTensor
import LocalHessianPull

/-! # Sharpness on the gravitational Chern–Simons label

The local law is verified on arbitrary pairs of realizable two-jets. It
permits a nonzero alternating response on circularly polarized tensors,
while forcing zero diagonal response on linear polarizations. -/
noncomputable section
namespace ADM.Quantum.LocalHessian
open TorusSpace Wheeler HJ
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value

variable {r : ℝ} {x p : Point}

private theorem trace_pair {A B U V : Tensor R}
    (ha : ∀ i j, Matches r x p 1 (A i j) (B i j))
    (hu : ∀ i j, Matches r x p 2 (U i j) (V i j)) :
    Matches r x p 3 (ADM.Chern.tr A U) (ADM.Chern.tr B V) :=
  Matches.sum fun i => Matches.sum fun j => (ha i j).mul (hu j i)

private theorem density_pair {G H : Connection R}
    (hg : ∀ i j k, Matches r x p 1 (G i j k) (H i j k))
    (hd : ∀ a i j k, Matches r x p 2 (chart.d a (G i j k)) (chart.d a (H i j k))) :
    Matches r x p 3 (ADM.Chern.density chart G) (ADM.Chern.density chart H) := by
  have e (i j k : I) : Matches r x p 3
      (ADM.Chern.tr (slice G i) (dT chart j (slice G k) - dT chart k (slice G j)) +
        constR R (2/3) * ADM.Chern.tr (slice G i)
          (act (slice G j) (slice G k) - act (slice G k) (slice G j)))
      (ADM.Chern.tr (slice H i) (dT chart j (slice H k) - dT chart k (slice H j)) +
        constR R (2/3) * ADM.Chern.tr (slice H i)
          (act (slice H j) (slice H k) - act (slice H k) (slice H j))) := by
    refine Matches.add (trace_pair (fun a b => hg a i b) ?_)
      ((Matches.constant r x p (2/3)).mul (trace_pair (fun a b => hg a i b) ?_))
    · intro a b
      exact (hd j a k b).sub (hd k a j b)
    · intro a b
      exact (Matches.sum fun l => (hg a j l).mul (hg l k b)).sub
        (Matches.sum fun l => (hg a k l).mul (hg l j b))
  exact ((e 0 1 2).add (e 1 2 0)).add (e 2 0 1)

theorem chern_natural : Natural Chern.label := by
  refine ⟨2,?_⟩
  intro r _ z y x p h
  have hq (i j : I) : Matches r x p 2 ((g z).q i j) ((g y).q i j) :=
    h (some (i,j)) [] (by simp)
  have hd (l i j : I) : Matches r x p 3
      (chart.d l ((g z).q i j)) (chart.d l ((g y).q i j)) :=
    h (some (i,j)) [l] (by simp)
  have hdd (k l i j : I) : Matches r x p 4
      (chart.d k (chart.d l ((g z).q i j))) (chart.d k (chart.d l ((g y).q i j))) :=
    h (some (i,j)) [k,l] (by simp)
  rw [Chern.read_label,Chern.read_label]
  exact density_pair (connection hq hd) (connection_d hq hd hdd)

theorem chern_cover : Cover (ofLabel Chern.label).val := chern_natural.cover

theorem chern_scale : Scale (ofLabel Chern.label).val := by
  apply scale_of_zero
  exact (show scaleAt (ofLabel Chern.label) = (0:ℝ) • ofLabel Chern.label from
    Chern.weight_zero).trans (zero_smul _ _)

theorem chern_copy {k : ℕ} (hk : 0 < k) (b : Point) (z : Q) :
    v₀ (copyAt k b z) Chern.label = (k:ℝ)^3 * v₀ z Chern.label :=
  copy_value chern_cover chern_scale hk b z

theorem sharp : ∃ a : L, Natural a ∧ Scale (ofLabel a).val ∧
    response (region.hess (flat 0) a) (Chern.Helicity.circular 1 1) = 2 := by
  refine ⟨Chern.label,chern_natural,chern_scale,?_⟩
  change Chern.Helicity.hessian (Chern.Helicity.circular 1 1) = 2
  rw [Chern.Helicity.hessian_circular]
  norm_num

#print axioms chern_natural
#print axioms chern_cover
#print axioms chern_scale
#print axioms sharp
end ADM.Quantum.LocalHessian
