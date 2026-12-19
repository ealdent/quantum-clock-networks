import Calibration
import Locality

/-!
Compose the locality and calibration proofs. A model supplies S, a carrier
for vectors, a family of common constraints whose kernel is the code, a
zero vector, a weight, selected outcomes and readout sites. This theorem
makes no reference to time, any graph direction, or any ordered schedule.
-/
namespace Certification
open Calibration Locality Lean.Grind
variable {S I E A R : Type}

structure Test (M : Model S I E R) (H : A → S → S) (zero : S)
    (touch : A → E → Bool) where
  ker : ∀ z, M.kernel z ↔ ∀ a, H a z = zero
  compat : ∀ a b t, M.select a (M.select b t) = M.select b (M.select a t)
  off : ∀ a e, touch a e = false → ∀ z, H a (M.select e z) = M.select e (H a z)
  hom : ∀ e, M.select e zero = zero
  check : ∀ xs, distinct M xs → ∀ a,
    H a (filtered M (xs.filter (touch a))) = zero

variable (M : Model S I E R) {H : A → S → S} {zero : S} {touch : A → E → Bool}

theorem apply_masks (es : List E) :
    filtered M es = many M.select M.source es := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [filtered, many, ih]

theorem closure (t : Test M H zero touch) : closed M := by
  intro xs hd
  rw [t.ker, apply_masks]
  apply joint M.select H touch t.compat M.source zero xs t.off t.hom
  intro a
  rw [← apply_masks]
  exact t.check xs hd a

variable [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

/-- A local certificate gives both the product probability and, whenever
that probability is nonzero, equality to the independently forced ray.
Extra pins for unselected sites, if any, must be accounted for in the
uniqueness hypothesis or included as common constraints. -/
theorem certified {Y : Type} (t : Test M H zero touch)
    {r : I → R} {p : E → R} (hr : ∀ i, 0 < r i) (hc : calibrated M r)
    (hp : pinned M p) (hz : M.weight zero = 0)
    (pins : E → S → Prop) (hit : ∀ a z, pins a (M.select a z))
    (es : List E) (hd : distinct M es)
    (ray : S → Y) (forced : Y)
    (unique : ∀ z, z ≠ zero → M.kernel z →
      (∀ e ∈ es, pins e z) → ray z = forced) :
    mass M es = product p es * M.weight M.source ∧
    (product p es * M.weight M.source ≠ 0 → ray (filtered M es) = forced) := by
  have h := joint_product M (closure M t) hr hc hp es hd
  refine ⟨h, ?_⟩
  intro live
  apply unique _ _ (closure M t es hd)
  · rw [apply_masks]
    exact new_pins M.select pins t.compat hit M.source es
  · intro bad
    exact live (h.symm.trans (by rw [mass, bad, hz]))

end Certification
