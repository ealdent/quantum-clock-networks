import SliceWeylModeTrace

/-! # Exact change under a conformal multiplier

At the event write s = exp (2 f), u = df and F = ∂²f. The definitions
rescaledD and rescaledDD record the product rule after factoring out s.
The proof works for an arbitrary nondegenerate metric. -/
noncomputable section
namespace ADM.Slice.Tidal.Mode
open Quantum Filter Set
open scoped Real Topology
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

variable {g b : Two}

def rescaledD (g : Two) (u : One) (d : Three) : Three :=
  fun i j k => d i j k + 2*u i*g j k

def rescaledDD (g : Two) (u : One) (F : Two) (d : Three) (D : Four) : Four :=
  fun i j k l => D i j k l + 2*u i*d j k l + 2*u j*d i k l +
    (2*F i j + 4*u i*u j)*g k l

def correction (g b : Two) (u : One) (F : Two) (d : Three) : Two :=
  fun i j => dot4 b (connection d i j) u - F i j + u i*u j - dot4 b u u/2*g i j

private def addend (g : Two) (u : One) (i j : Axis) : One :=
  u i • g j + u j • g i - g i j • u

private theorem connection_D (hg : Symmetric g) (u : One) (d : Three) (i j : Axis) :
    connection (rescaledD g u d) i j = connection d i j + addend g u i j := by
  funext l
  simp only [connection,rescaledD,addend,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [hg l i,hg l j]
  ring

private theorem dot4_add (b : Two) (u v w : One) :
    dot4 b u (v+w) = dot4 b u v + dot4 b u w := by
  simp only [dot4,trace,Pi.add_apply,mul_add,Finset.sum_add_distrib]

private theorem dot4_sub (b : Two) (u v w : One) :
    dot4 b u (v-w) = dot4 b u v - dot4 b u w := by
  simp only [dot4,trace,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

private theorem dot4_mul (b : Two) (u v : One) (s : ℝ) :
    dot4 b u (s • v) = s * dot4 b u v := by
  simp only [dot4,trace,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm s]

private theorem Dual.dot_addend (h : Dual g b) (u v : One) (i j : Axis) :
    dot4 b v (addend g u i j) = u i*v j + u j*v i - g i j*dot4 b v u := by
  rw [addend,dot4_sub,dot4_add,dot4_mul,dot4_mul,dot4_mul,h.dot_row,h.dot_row]

private theorem Dual.dot_connection_D (h : Dual g b) (u : One) (d : Three) (i l j k : Axis) :
    dot4 b (connection (rescaledD g u d) i l) (connection (rescaledD g u d) j k) =
      dot4 b (connection d i l) (connection d j k)
      + (u i * connection d j k l + u l * connection d j k i - g i l * dot4 b (connection d j k) u)
      + (u j * connection d i l k + u k * connection d i l j - g j k * dot4 b (connection d i l) u)
      + (u j*(u i*g l k +u l*g i k -g i l*u k) + u k*(u i*g l j+u l*g i j -g i l*u j)
        -g j k*(2*u i*u l - g i l*dot4 b u u)) := by
  rw [connection_D h.sym,connection_D h.sym,dot4_add,h.dot_symm _ (connection d j k),dot4_add,
    h.dot_symm (connection d j k) (connection d i l),h.dot_addend,h.dot_addend,
    h.dot_symm (connection d i l + addend g u i l) u,dot4_add,h.dot_addend,h.dot_symm u (connection d i l)]
  simp only [Pi.add_apply,addend,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem Dual.riemann_conformal (h : Dual g b) (u : One) (F : Two)
    (d : Three) (D : Four) (hd : ∀ i, Symmetric (d i)) :
    riemann b (rescaledD g u d) (rescaledDD g u F d D) =
      riemann b d D + kul g (correction g b u F d) := by
  funext i j k l
  simp only [riemann,h.dot_connection_D,curvature,rescaledDD,Pi.add_apply,kul,correction,connection]
  have hs : ∀ x y, g x y = g y x := h.sym
  have hds : ∀ a b c, d a b c = d a c b := hd
  simp only [hs,hds]
  ring

theorem connection_scale (s : ℝ) (d : Three) (i j : Axis) :
    connection (s • d) i j = s • connection d i j := by
  funext l
  simp only [connection,Pi.smul_apply,smul_eq_mul]
  ring

theorem curvature_scale (s : ℝ) (D : Four) : curvature (s • D) = s • curvature D := by
  funext i j k l
  simp only [curvature,Pi.smul_apply,smul_eq_mul]
  ring

theorem dot4_scale (b : Two) (u v : One) (s : ℝ) :
    dot4 b (s • u) (s • v) = s^2 * dot4 b u v := by
  simp only [dot4,trace,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem riemann_scale (b : Two) (d : Three) (D : Four) {s : ℝ} (hs : s ≠ 0) :
    riemann (s⁻¹ • b) (s • d) (s • D) = s • riemann b d D := by
  funext i j k l
  simp only [riemann,curvature_scale,connection_scale,dot4_scale]
  simp only [riemann,dot4,trace_scale_left,Pi.smul_apply,smul_eq_mul]
  field_simp

theorem Dual.conformal (h : Dual g b) (u : One) (F : Two)
    (d : Three) (D : Four) (hd : ∀ i, Symmetric (d i)) {s : ℝ} (hs : s ≠ 0) :
    field (s • g) (s⁻¹ • b) (s • rescaledD g u d) (s • rescaledDD g u F d D) =
      s • field g b d D := by
  rw [field,riemann_scale _ _ _ hs,weyl_scale _ _ _ hs,h.riemann_conformal _ _ _ _ hd,
    weyl_add,h.weyl_kul,add_zero,field]

#print axioms Dual.riemann_conformal
#print axioms Dual.conformal
end ADM.Slice.Tidal.Mode
