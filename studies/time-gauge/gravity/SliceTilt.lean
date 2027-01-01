import SliceFrame
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Group.Invertible.Basic

/-! # Recovering the inverse spacetime metric from independent graph tilts

The entries at one event need not commute with one another. The two events
have fixed symmetric bilinear forms, while the normals may vary with the graph.
-/

noncomputable section
namespace ADM.Slice
open Filter
open scoped Topology

/-- Time is `none`, and `some i` is spatial. -/
abbrev TiltIndex := Option (Fin 3)

/-- The graph conormal in the time and spatial coordinates of `SliceFrame`. -/
def tiltCovector (p : X) : V := (1, -p)

/-- Coordinate covectors of the time and spatial factors of `V`. -/
def tiltAxis : TiltIndex → V
  | none => (1, 0)
  | some i => (0, Pi.single i 1)

section Polarization
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Operator-valued inverse metric at one event, evaluated on real covectors. -/
abbrev TiltMetric (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] :=
  V →L[ℝ] V →L[ℝ] A

/-- The four-by-four matrix of inverse metric components. -/
def tiltMatrix (G : TiltMetric A) : Matrix TiltIndex TiltIndex A :=
  Matrix.of fun i j => G (tiltAxis i) (tiltAxis j)

/-- The contraction β = n⁰ − ∑ pᵢ nⁱ. -/
def tiltBeta (p : X) (n : TiltIndex → A) : A :=
  n none - ∑ i : Fin 3, p i • n (some i)

/-- Equation (4) only constrains the square of the contraction. -/
def TiltUnit (G : TiltMetric A) (p : X) (n : TiltIndex → A) : Prop :=
  tiltBeta p n ^ 2 = -G (tiltCovector p) (tiltCovector p)

/-- Cross-commuting components give cross-commuting contractions by real linearity. -/
theorem tiltBeta_commute {n m : TiltIndex → A} (h : ∀ i j, Commute (n i) (m j))
    (p q : X) : Commute (tiltBeta p n) (tiltBeta q m) := by
  have aux (i : TiltIndex) : Commute (n i) (tiltBeta q m) :=
    (h i none).sub_right (Commute.sum_right _ _ _ fun j _ => (h i (some j)).smul_right (q j))
  exact (aux none).sub_left (Commute.sum_left _ _ _ fun i _ => (aux (some i)).smul_left (p i))

/-- Homogeneity extends the graph test to an open neighborhood of the time covector. -/
private theorem tilt_cone {G : TiltMetric A} {a : A}
    (h : ∀ᶠ p in 𝓝 (0 : X), Commute (G (tiltCovector p) (tiltCovector p)) a) :
    ∀ᶠ w in 𝓝 ((1, 0) : V), Commute (G w w) a := by
  have hc : ContinuousAt (fun w : V => -(w.1⁻¹ • w.2)) ((1, 0) : V) :=
    ((continuous_fst.continuousAt.inv₀ one_ne_zero).smul continuous_snd.continuousAt).neg
  have ht : Tendsto (fun w : V => -(w.1⁻¹ • w.2)) (𝓝 ((1, 0) : V)) (𝓝 0) := by
    simpa using hc.tendsto
  have hn : ∀ᶠ w in 𝓝 ((1, 0) : V), w.1 ≠ 0 :=
    continuous_fst.continuousAt.eventually (eventually_ne_nhds one_ne_zero)
  filter_upwards [ht.eventually h, hn] with w hw hw₁
  let k := tiltCovector (-(w.1⁻¹ • w.2))
  have he : w.1 • k = w := by
    simp [k, tiltCovector, Prod.smul_mk, smul_inv_smul₀ hw₁]
  have hs : Commute (G (w.1 • k) (w.1 • k)) a := by
    simp only [map_smul, ContinuousLinearMap.smul_apply]
    exact (hw.smul_left w.1).smul_left w.1
  rwa [he] at hs

/-- For a symmetric form, the mixed second difference at the time covector
recovers an arbitrary entry. Only a neighborhood of horizontal tilts is used. -/
theorem tilt_polarize {G : TiltMetric A} {a : A}
    (hsym : ∀ u v, G u v = G v u)
    (h : ∀ᶠ p in 𝓝 (0 : X), Commute (G (tiltCovector p) (tiltCovector p)) a)
    (u v : V) : Commute (G u v) a := by
  let e : V := (1, 0)
  have hc := tilt_cone h
  have line (w : V) : ∀ᶠ t : ℝ in 𝓝 0, Commute (G (e + t • w) (e + t • w)) a := by
    have ht : Tendsto (fun t : ℝ => e + t • w) (𝓝 0) (𝓝 e) := by
      simpa using (continuous_const.add (continuous_id.smul continuous_const) :
        Continuous (fun t : ℝ => e + t • w)).tendsto 0
    exact ht.eventually hc
  have hne : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := eventually_mem_nhdsWithin
  obtain ⟨t, ht, huv, hu, hv⟩ :=
    (hne.and (eventually_nhdsWithin_of_eventually_nhds
      ((line (u + v)).and ((line u).and (line v))))).exists
  have diff : G (e + t • (u + v)) (e + t • (u + v))
      - G (e + t • u) (e + t • u) - G (e + t • v) (e + t • v) + G e e =
      (2 * t * t) • G u v := by
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      hsym v u]
    module
  have hscale : 2 * t * t ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero ht) ht
  rw [← Commute.smul_left_iff₀ hscale, ← diff]
  exact ((huv.sub_left hu).sub_left hv).add_left hc.self_of_nhds

/-- Equations (3) and (4) imply (5). The witnesses are chosen *per pair* of
slopes, with no assumption that a normal depends only on its own event's slope. -/
theorem tilt_metric_commute {G H : TiltMetric A}
    (hG : ∀ u v, G u v = G v u) (hH : ∀ u v, H u v = H v u)
    (h : ∀ᶠ pq in 𝓝 ((0, 0) : X × X), ∃ n m : TiltIndex → A,
      TiltUnit G pq.1 n ∧ TiltUnit H pq.2 m ∧ ∀ i j, Commute (n i) (m j))
    (u v w z : V) : Commute (G u v) (H w z) := by
  rw [nhds_prod_eq] at h
  apply tilt_polarize hG
  filter_upwards [h.curry] with p hp
  apply Commute.symm
  apply tilt_polarize hH
  filter_upwards [hp] with q hq
  obtain ⟨n, m, hn, hm, hnm⟩ := hq
  have hc := (tiltBeta_commute hnm p q).pow_pow 2 2
  unfold TiltUnit at hn hm
  rw [hn, hm, Commute.neg_left_iff, Commute.neg_right_iff] at hc
  exact hc.symm

/-- Specialization to separate normal fields on independent neighborhoods. -/
theorem tilt_metric_commute_of_normals {G H : TiltMetric A} {n m : X → TiltIndex → A}
    (hG : ∀ u v, G u v = G v u) (hH : ∀ u v, H u v = H v u)
    (hn : ∀ᶠ p in 𝓝 (0 : X), TiltUnit G p (n p))
    (hm : ∀ᶠ q in 𝓝 (0 : X), TiltUnit H q (m q))
    (hc : ∀ᶠ pq in 𝓝 ((0, 0) : X × X), ∀ i j, Commute (n pq.1 i) (m pq.2 j))
    (u v w z : V) : Commute (G u v) (H w z) := by
  refine tilt_metric_commute hG hH ?_ u v w z
  filter_upwards [hc, hn.prod_nhds hm] with pq hcomm hunit
  exact ⟨n pq.1, m pq.2, hunit.1, hunit.2, hcomm⟩

/-- Equation (5) in coordinates, ready for `tilt_inverses_commute`. -/
theorem tilt_entries_commute {G H : TiltMetric A}
    (h : ∀ u v w z, Commute (G u v) (H w z)) (i j k l : TiltIndex) :
    Commute (tiltMatrix G i j) (tiltMatrix H k l) :=
  h (tiltAxis i) (tiltAxis j) (tiltAxis k) (tiltAxis l)

#print axioms tiltBeta_commute
#print axioms tilt_polarize
#print axioms tilt_metric_commute
#print axioms tilt_metric_commute_of_normals
#print axioms tilt_entries_commute

end Polarization

section Inversion
variable {R I J : Type*} [Semiring R] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- An element commuting with every entry of a block matrix also commutes
with every entry of its two-sided inverse. -/
theorem tilt_inverse_entry_commute {M : Matrix I I R} [Invertible M] {a : R}
    (h : ∀ i j, Commute (M i j) a) (i j : I) : Commute ((⅟M) i j) a := by
  have hc : Commute M (Matrix.diagonal (fun _ : I => a)) := by
    apply Matrix.ext
    intro k l
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact (h k l).eq
  have he := congrArg (fun B : Matrix I I R => B i j) hc.invOf_left.eq
  simpa only [Matrix.mul_diagonal, Matrix.diagonal_mul] using he

/-- Entrywise cross-commutation survives inversion at both events.
The two block sizes may differ. -/
theorem tilt_inverses_commute {M : Matrix I I R} {N : Matrix J J R}
    [Invertible M] [Invertible N] (h : ∀ i j k l, Commute (M i j) (N k l))
    (i j : I) (k l : J) : Commute ((⅟M) i j) ((⅟N) k l) := by
  apply tilt_inverse_entry_commute (M := M) _ i j
  intro r s
  exact (tilt_inverse_entry_commute (M := N) (fun t u => (h r s t u).symm) k l).symm

#print axioms tilt_inverse_entry_commute
#print axioms tilt_inverses_commute

end Inversion
end ADM.Slice
