import HalfPhysicalHermite
import OscillatorSelection

/-! # Second quantization of a real profile on the actual polynomial algebra -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator
open TorusSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2100

open Axis

theorem commute_d (f g : R) (p : P) : d f (d g p) = d g (d f p) := by
  induction p using polys_induction with
  | constant z => rw [d_lit,d_lit,map_zero,map_zero]
  | add p q ih ik => simp only [map_add,ih,ik]
  | step h p ih => rw [d_step,d_step,map_add,map_add,map_smul,map_smul,d_step,d_step,ih]; abel

theorem cross (f g : R) (p : P) :
    d f (rise g p) = B g f • p + rise g (d f p) := by
  rw [rise_apply,map_sub,d_step,commute_d,rise_apply,add_sub_assoc]

theorem rise_commute (f g : R) (p : P) : rise f (rise g p) = rise g (rise f p) := by
  simp only [rise_apply,map_sub,d_step,commute_d f g,B_symm f g]
  rw [mul_left_comm (field f)]
  abel

theorem B_mul (L f g : R) : B (L*f) g = B f (L*g) := by
  rw [B,B,mul_assoc,mul_left_comm]

theorem form_ext {p q : P} (h : ∀ x, form p x = form q x) : p = q := by
  apply sub_eq_zero.mp
  rw [←form_definite,map_sub form,LinearMap.sub_apply,h,sub_self]

/-- A recursive graph on creation words avoids quotienting formal
polynomial presentations. Its symmetry forces presentation independence. -/
inductive NumberGraph (L : R) : P → P → Prop
  | const (z : ℂ) : NumberGraph L (lit z) 0
  | add {p q u v} : NumberGraph L p u → NumberGraph L q v → NumberGraph L (p+q) (u+v)
  | scale (c : ℂ) {p u} : NumberGraph L p u → NumberGraph L (c • p) (c • u)
  | up (f : R) {p u} : NumberGraph L p u →
      NumberGraph L (rise f p) (rise (L*f) p + rise f u)

namespace NumberGraph
variable {L : R} {p q u v : P}

theorem down (h : NumberGraph L p u) (g : R) :
    NumberGraph L (d g p) (d g u - d (L*g) p) := by
  induction h with
  | const z =>
    rw [d_lit,d_lit,map_zero,sub_zero]
    exact const 0
  | add h k ih ik =>
    rw [map_add,map_add,map_add,add_sub_add_comm]
    exact ih.add ik
  | scale c h ih =>
    rw [map_smul,map_smul,map_smul,←smul_sub]
    exact scale c ih
  | @up f p u h ih =>
    rw [cross,map_add,cross,cross,cross,B_mul]
    convert (scale (B f g) h).add (up f ih) using 1
    rw [map_sub]
    abel

theorem total (L : R) (p : P) : ∃ u, NumberGraph L p u := by
  induction p using polys_induction with
  | constant z => exact ⟨_,const z⟩
  | add p q ih ik =>
    obtain ⟨_,h⟩ := ih
    obtain ⟨_,k⟩ := ik
    exact ⟨_,h.add k⟩
  | step f p ih =>
    obtain ⟨_,h⟩ := ih
    have a := (up f h).add (h.down f)
    rw [rise_apply,sub_add_cancel] at a
    exact ⟨_,a⟩

theorem empty (h : NumberGraph L p u) (z : ℂ) : form (lit z) u = 0 := by
  induction h with
  | const c => rw [map_zero]
  | add h k ih ik => rw [map_add,ih,ik,add_zero]
  | scale c h ih => rw [map_smul,ih,smul_zero]
  | up f h ih =>
    rw [map_add,rise_swap,rise_swap,d_lit,d_lit,map_zero,LinearMap.zero_apply,
      LinearMap.zero_apply,zero_add]

theorem symmetric (h : NumberGraph L p u) (k : NumberGraph L q v) :
    form u q = form p v := by
  induction h generalizing q v with
  | const z => rw [k.empty,map_zero,LinearMap.zero_apply]
  | add h h' ih ik =>
    simp only [map_add,LinearMap.add_apply,ih k,ik k]
  | scale c h ih =>
    simp only [map_smulₛₗ,LinearMap.smul_apply,ih k]
  | @up f p u h ih =>
    have he := ih (k.down f)
    rw [map_sub] at he
    rw [map_add,LinearMap.add_apply,rise_form,rise_form,rise_form,he]
    abel

theorem unique (h : NumberGraph L p u) (k : NumberGraph L p v) : u = v := by
  apply form_ext
  intro z
  obtain ⟨_,hz⟩ := total L z
  exact (h.symmetric hz).trans (k.symmetric hz).symm

end NumberGraph

def number (L : R) : Module.End ℂ P where
  toFun p := (NumberGraph.total L p).choose
  map_add' p q := (NumberGraph.total L _).choose_spec.unique
    ((NumberGraph.total L p).choose_spec.add (NumberGraph.total L q).choose_spec)
  map_smul' c p := (NumberGraph.total L _).choose_spec.unique
    (NumberGraph.scale c (NumberGraph.total L p).choose_spec)

theorem number_graph (L : R) (p : P) : NumberGraph L p (number L p) :=
  (NumberGraph.total L p).choose_spec

theorem number_symmetric (L : R) (p q : P) : form (number L p) q = form p (number L q) :=
  (number_graph L p).symmetric (number_graph L q)

theorem number_lit (L : R) (z : ℂ) : number L (lit z) = 0 :=
  (number_graph L _).unique (.const z)

theorem number_one (L : R) : number L 1 = 0 := number_lit L 1

theorem number_rise (L f : R) (p : P) :
    number L (rise f p) = rise (L*f) p + rise f (number L p) :=
  (number_graph L _).unique (.up f (number_graph L p))

theorem number_down (L f : R) (p : P) :
    number L (d f p) = d f (number L p) - d (L*f) p :=
  (number_graph L _).unique ((number_graph L p).down f)

theorem number_field (L f : R) (p : P) :
    number L (field f * p) = field (L*f)*p - (2:ℂ) • d (L*f) p + field f * number L p := by
  have h := number_rise L f p
  rw [rise_apply,map_sub,number_down,rise_apply,rise_apply] at h
  rw [show (2:ℂ) = 1 + 1 by norm_num,add_smul,one_smul]
  rw [sub_eq_iff_eq_add.mp h]
  abel

#print axioms NumberGraph.unique
#print axioms number_symmetric
#print axioms number_rise
#print axioms number_down
#print axioms number_field
end ADM.Quantum.HalfFock.Oscillator
