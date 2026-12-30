import ModularTime.GowResonance

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}

def diff (r : ℝ) :=
  1/4-61*r^2/128+19563*r^4/8192+r^6*(residualJ r-residualL r)
def skew (r : ℝ) :=
  5/32-489*r^2/1024+r^4*residualK r

theorem diff_eq (r : ℝ) : J₀ r-L₀ r=r^2*diff r := by
  rw [seriesJ,seriesL];unfold diff;ring
theorem skew_eq (r : ℝ) : K₀ r=r^3*skew r := by
  rw [seriesK];unfold skew;ring

def rotation (x y h c d : ℝ) :=
    -x^2*diff (h*x)*(d^2*Q₀ (h*y)+2*c*d*R₀ (h*y))+
    h*x^3*skew (h*x)*(4*d^2*R₀ (h*y)-2*c*d*Q₀ (h*y))

theorem rotate (x y h c d : ℝ) (unit : c^2+d^2=1) :
    normForm (h*x) (c*A (h*y)-d*B (h*y)) (d*A (h*y)+c*B (h*y)) =
    center x y h + h^2*rotation x y h c d := by
  have e : normForm (h*x) (c*A (h*y)-d*B (h*y)) (d*A (h*y)+c*B (h*y)) =
      (c^2+d^2)*center x y h +
      (-(J₀ (h*x)-L₀ (h*x))*(d^2*Q₀ (h*y)+2*c*d*R₀ (h*y))+
        K₀ (h*x)*(4*d^2*R₀ (h*y)-2*c*d*Q₀ (h*y))) := by
    unfold normForm center I₀ Q₀ R₀
    ring
  rw [e,unit,diff_eq,skew_eq,rotation]
  ring

theorem rotation_zero (x y c d : ℝ) :
    rotation x y 0 c d = -(x^2*d^2)/4 := by
  simp [rotation,diff,Q₀,R₀,A,B]
  ring

theorem norm_change (r u v e f : ℝ) :
    normForm r (u-e) (v-f)-normForm r u v =
      (J₀ r*(e-2*u)+2*K₀ r*(v-f))*e +
      (L₀ r*(f-2*v)+2*K₀ r*u)*f := by
  unfold normForm
  ring

end ModularTime.Gowdy

