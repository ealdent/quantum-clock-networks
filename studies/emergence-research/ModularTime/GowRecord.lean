import ModularTime.GowRotation
import ModularTime.GowAccuracy

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}

def X (y h c d : ℝ) := c*A (h*y)-d*B (h*y)
def Y (y h c d : ℝ) := d*A (h*y)+c*B (h*y)

def first (x y h c d e f : ℝ) :=
  J₀ (h*x)*(e-2*X y h c d)+2*K₀ (h*x)*(Y y h c d-f)
def second (x y h c d f : ℝ) :=
  L₀ (h*x)*(f-2*Y y h c d)+2*K₀ (h*x)*X y h c d
def fit (x y h c d : ℝ) := main x y h+h^2*rotation x y h c d

/-- A power measurement with the same vacuum launch at every harmonic.
The observation is an ensemble variance, not a single field draw. -/
def Sample (s t h p : ℝ) : Prop :=
  ∃ a b, p=a^2+b^2 ∧ Nonempty (Ray h s t a b)

theorem Sample.expand {p c d : ℝ} (r : Sample s t h p)
    (hc : cos ((t-s)/h)=c) (hd : sin ((t-s)/h)=d) :
    ∃ e f, |e| ≤ err s t*h^7 ∧ |f| ≤ err s t*h^7 ∧
      det (h*s⁻¹)^2*p = fit s⁻¹ t⁻¹ h c d + h^8*high s⁻¹ t⁻¹ h +
        first s⁻¹ t⁻¹ h c d e f*e+second s⁻¹ t⁻¹ h c d f*f := by
  obtain ⟨a,b,rfl,⟨w⟩⟩ := r
  let u := A (h*s⁻¹)*a+C (h*s⁻¹)*b
  let v := B (h*s⁻¹)*a+D (h*s⁻¹)*b
  let e := X t⁻¹ h c d-u
  let f := Y t⁻¹ h c d-v
  refine ⟨e,f,?_,?_,?_⟩
  · simpa only [e,u,X,← hc,← hd,div_eq_mul_inv] using w.one
  · simpa only [f,v,Y,← hc,← hd,div_eq_mul_inv] using w.two
  have unit : c^2+d^2=1 := by rw [← hc,← hd,cos_sq_add_sin_sq]
  have g := norm_change (h*s⁻¹) (X t⁻¹ h c d) (Y t⁻¹ h c d) e f
  rw [show X t⁻¹ h c d-e=u from sub_sub_cancel _ _,
      show Y t⁻¹ h c d-f=v from sub_sub_cancel _ _] at g
  have z : normForm (h*s⁻¹) (X t⁻¹ h c d) (Y t⁻¹ h c d) =
      center s⁻¹ t⁻¹ h + h^2 * rotation s⁻¹ t⁻¹ h c d := rotate _ _ _ _ _ unit
  rw [z,sixth] at g
  rw [← reconstruct]
  change normForm (h*s⁻¹) u v = _
  unfold fit first second
  linarith only [g]

theorem det_error (x h : ℝ) :
    det (h*x)^2-1 = h^8*(x^8*residualDet (h*x)*(det (h*x)+1)) := by
  rw [determinant]
  ring

end ModularTime.Gowdy

