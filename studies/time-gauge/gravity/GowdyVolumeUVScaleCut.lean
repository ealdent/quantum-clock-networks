import GowdyVolumeUVScaleQuantum
import GowdyVolumeUVMode

/-! # The actual finite propagators obey the charge constraint and Schrödinger equation -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

/-- Active coordinates of a product word, embedded in the two traveling modes. -/
def active (J : ℕ) (f : Product.Word ground) (p : Mode.Configuration) : ℂ :=
  ∏ i ∈ Finset.range J, embed (f.val i) (p i)

theorem active_constraint (J : ℕ) (f : Product.Word ground) :
    Mode.totalCharge (Finset.range J) (active J f) = 0 ∧
    ∀ θ, Mode.translate (Finset.range J) θ (active J f) = active J f :=
  Mode.diagonal_product _ (fun n j => f.val n j)

def activeFlow (J : ℕ) (k a t : ℝ) (f : Product.Word ground) :=
  Product.change (Finset.range J) (bare k a t) f

theorem active_cutoff (J : ℕ) (k a t : ℝ) (f : Product.Word ground) :
    Product.cutoff ground (bare k a t) J (Product.ket f) =
      Product.ket (activeFlow J k a t f) := Product.cutoff_ket _ _ _ _

theorem active_equation {k : ℝ} (hk : k ≠ 0) (J : ℕ) (a b : ℝ)
    (f : Product.Word ground) (p : Mode.Configuration) :
    HasDerivAt (fun t => active J (activeFlow J k a t f) p)
      (-Complex.I * Mode.totalH (Finset.range J) k b (active J (activeFlow J k a b f)) p) b := by
  have hr (t : ℝ) : active J (activeFlow J k a t f) =
      fun q => ∏ n ∈ Finset.range J, embed (bare k a t n (f.val n)) (q n) := by
    funext q
    exact Finset.prod_congr rfl fun n hn => by rw [activeFlow,Product.change_apply,if_pos hn]
  simp only [hr]
  apply Mode.product_evolves (x := fun n t => embed (bare k a t n (f.val n)))
  intro n _ q
  rw [LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul]
  exact bare_equation hk _ _ _ _ _

#print axioms active_constraint
#print axioms active_cutoff
#print axioms active_equation

end ADM.Gowdy.VolumeUV
