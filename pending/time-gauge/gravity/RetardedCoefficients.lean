import RetardedPotential

/-! # Both contributions to the principal normal response

The functions geoRest and matterRest keep terms depending only on fg.
Those terms need not vanish as local densities.
-/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000


def geoRest (p : R) : L :=
  (c p * V 1 weight - half L * c p * weight ^ 2) * Conformal.curvature +
     8 * lap (c p * V 1 weight)

def matterRest (p : R) : L :=
  (half L ^ 2 * c p * weight ^ 2 - half L * (c p * V 1 weight)) * B scalar scalar +
     2 * B (c p * V 1 metric.w) scalar

private theorem geo_alg {A : Type} [CommRing A] (l h x y p r d z i j k : A)
    (hh : 2*h=1) :
    -(3*h*(y*p)*l) * (x*p*r+8*i) +
        l * (x*y*d*r + x*p*(y*p*r-4*j) + (0*i+8*(y*p*i+z+k))) =
    l * (((x*y*d-h*(x*y)*p^2)*r + 8*k) + 8*z -
      4*p*(x*j) - 4*p*(y*i)) := by
  linear_combination -(l * y * p * (x*p*r+12*i)) * hh

theorem VV_geom (f g s : R) :
    V g (V f (geom s)) =
      Half.lapse s * (geoRest (f*g) + 8 * B (c f * weight) (c g * weight) -
        4 * weight * (c f * lap (c g * weight)) -
        4 * weight * (c g * lap (c f * weight))) := by
  rw [V_geom,V_mul,V_lapse,map_add,V_mul,V_chi,V_curvature,V_mul g 8,V_eight,V_lap,V_chi,
    geoRest,c_mul,chi,chi]
  exact geo_alg (A := L) _ _ _ _ _ _ _ _ _ _ _ (two_half (R := L))

private theorem matter_alg {A : Type} [CommRing A] (l h x y p r d z i j k : A)
    (hh : 2*h=1) :
    -(3*h*(y*p)*l) * (-(h*(x*p)*r)+2*i) +
      l * (-((0*(x*p)+h*(x*y*d))*r+h*(x*p)*(y*p*r+j+j)) +
        (0*i + 2*(y*p*i+k+z))) =
    l * (((h^2*(x*y)*p^2-h*(x*y*d))*r + 2*k) + 2*z -
      p*(x*j) - p*(y*i)) := by
  linear_combination (l * (h*x*y*p^2*r - x*p*j - 3*y*p*i)) * hh

theorem VV_matter (f g s : R) :
    V g (V f (matter s)) =
      Half.lapse s * (matterRest (f*g) + 2 * B (c f * metric.w) (c g * metric.w) -
        weight * (c f * B (c g * metric.w) scalar) -
        weight * (c g * B (c f * metric.w) scalar)) := by
  rw [V_matter,V_mul,V_lapse,map_add,V_neg,V_mul,V_mul,V_h,V_chi,V_B,V_scalar,
    B_symm scalar (psi g),V_mul g 2,V_two,V_B,V_psi,V_scalar,
    matterRest,c_mul,chi,chi,psi,psi]
  exact matter_alg (A := L) _ _ _ _ _ _ _ _ _ _ _ (two_half (R := L))

theorem pol_geom (s a b f g : R) :
    pol a b f g (fun x y => V y (V x (geom s))) =
      32 * Half.lapse s * c f * c g * weight^2 * B (c a) (c b) := by
  simp only [VV_geom,pol_mul,pol_sub,pol_add,pol_joint,pol_B,pol_lap,pol_lap_swap]
  ring

theorem pol_matter (s a b f g : R) :
    pol a b f g (fun x y => V y (V x (matter s))) =
      4 * Half.lapse s * c f * c g * metric.w^2 * B (c a) (c b) := by
  simp only [VV_matter,pol_mul,pol_sub,pol_add,pol_joint,pol_B,pol_B_first,pol_B_second]
  ring

#print axioms VV_geom
#print axioms VV_matter
#print axioms pol_geom
#print axioms pol_matter
end ADM.Quantum.Retarded
