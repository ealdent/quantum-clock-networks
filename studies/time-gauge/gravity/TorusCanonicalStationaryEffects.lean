import TorusCanonicalStationaryBase

/-! # Exact finite-resolution adjoint, positivity and normalization laws -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Stationary
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (End neutral)
open Pair.Sample (signal)
open Sequence (origin)

set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c ε δ : ℝ} {u : Atlas s c} {A : Finset Site}
  {K : Set ↥neutral} {n m : ℕ} {P Q : instruments}

variable (ρ : TorusQuantum.Width) (w : Window u a)

theorem detector_star (hp : Supported A P.val) (hm : Disjoint A (Pair.band m)) (n : ℕ) :
    (detector w (star P) n m).val = star (detector w P n m).val := by
  simp only [detector,Control.detector_val,Bernstein.blend,installed]
  erw [star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  let t := Control.decoder w (Bernstein.node n k)
  have h := separate (install_support s c t.val hp) (Pointer.supported m).1 hm
  erw [← (Bernstein.W_commute h n k).eq,star_mul,
    (Bernstein.W_sa (Pointer.read_sa m) n k).star_eq,install_star]

theorem detector_sa (hp : Supported A P.val) (hs : IsSelfAdjoint P.val)
    (hm : Disjoint A (Pair.band m)) (n : ℕ) : IsSelfAdjoint (detector w P n m).val :=
  Control.detector_sa w (F:=installed s c P) (fun t => install_support s c t hp)
    (fun t => install_sa s c t hs) hm n

theorem observe_positive (W : Physical) {P : End} (h : Pair.Sample.Positive P) :
    Pair.Sample.Positive (observe W P) := by
  intro x
  rw [Pair.Sample.ev_eq,observe_apply,← W.inner_map_map x,
    LinearIsometryEquiv.apply_symm_apply]
  exact h (W x)

theorem detector_pos (hp : Supported A P.val) (hs : Pair.Sample.Positive P.val)
    (hm : Disjoint A (Pair.band m)) (n : ℕ) : Pair.Sample.Positive (detector w P n m).val := by
  refine Control.detector_pos w (F:=installed s c P) (fun t => install_support s c t hp)
    (fun t => ?_) hm n
  rw [installed,install_apply s c t hp]
  exact observe_positive _ hs

theorem observe_povm {l : ℕ} (W : Physical) {G : Fin l → End} (h : Pair.Sample.IsPOVM G) :
    Pair.Sample.IsPOVM (fun i => observe W (G i)) := by
  refine ⟨fun i => ?_,fun i => observe_positive _ (h.positive i),?_⟩
  · unfold IsSelfAdjoint
    rw [← observe_star,(h.selfadjoint i).star_eq]
  · change ∑ i, relabel W (G i) = 1
    rw [← map_sum,h.total,map_one]

theorem detector_povm {l : ℕ} {G : Fin l → instruments}
    (hp : ∀ i, Supported A (G i).val) (hs : Pair.Sample.IsPOVM (fun i => (G i).val))
    (hm : Disjoint A (Pair.band m)) (n : ℕ) :
    Pair.Sample.IsPOVM (fun i => (detector w (G i) n m).val) := by
  refine Control.detector_povm w (G:=fun i => installed s c (G i))
    (fun i t => install_support s c t (hp i)) (fun t => ?_) hm n
  have h (i : Fin l) := install_apply s c t.val (hp i)
  simp only [installed,h]
  exact observe_povm _ hs

theorem actual_povm {l : ℕ} {G : Fin l → instruments}
    (hp : ∀ i, Supported A (G i).val) (hs : Pair.Sample.IsPOVM (fun i => (G i).val))
    (hm : Disjoint A (Pair.band m)) (n : ℕ) (β : ScaleTT.Frame) (h : ℝ) (t : Reading a) :
    Pair.Sample.IsPOVM (fun i => actual ρ w β h n m (G i) t) :=
  observe_povm _ (detector_povm w hp hs hm n)

#print axioms detector_star
#print axioms detector_pos
#print axioms detector_povm
#print axioms actual_povm
end ADM.Quantum.Osgood.Quadratic.Canonical.Stationary
