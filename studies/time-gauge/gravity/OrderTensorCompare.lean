import ScalarIdeal
import OrderFamilySeries

/-! # Comparing two operators modulo the positive scalar ideal -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

namespace TensorSeries

structure Compares (A B : Op) : Prop where
  left : ∀ ⦃p⦄, p ∈ safe → A p ∈ safe
  right : ∀ ⦃p⦄, p ∈ safe → B p ∈ safe
  congr : ∀ ⦃p q⦄, p ∈ safe → q ∈ safe → p - q ∈ away → A p - B q ∈ away

variable {A B C D : Op}

theorem Compares.self (h : ∀ ⦃p⦄, p ∈ safe → A p ∈ safe)
    (k : ∀ ⦃p⦄, p ∈ away → A p ∈ away) : Compares A A :=
  ⟨h,h,by intro p q _ _ u; rw [←map_sub]; exact k u⟩

theorem Compares.zero (h : ∀ ⦃p⦄, p ∈ safe → A p ∈ away) : Compares A 0 :=
  ⟨fun _ u => away_le_safe (h u),fun _ _ => safe.zero_mem,
   by intro p q u _ _; rw [LinearMap.zero_apply,sub_zero]; exact h u⟩

theorem Compares.diff (e : Compares A B) {p : Wave} (k : p ∈ safe) :
    A p - B p ∈ away := e.congr k k (by rw [sub_self]; exact away.zero_mem)

theorem Compares.add (e : Compares A B) (f : Compares C D) : Compares (A+C) (B+D) := by
  refine ⟨fun _ k => safe.add_mem (e.left k) (f.left k),
    fun _ k => safe.add_mem (e.right k) (f.right k),?_⟩
  intro p q u v a
  rw [LinearMap.add_apply,LinearMap.add_apply,add_sub_add_comm]
  exact away.add_mem (e.congr u v a) (f.congr u v a)

theorem Compares.sub (e : Compares A B) (f : Compares C D) : Compares (A-C) (B-D) := by
  refine ⟨fun _ k => safe.sub_mem (e.left k) (f.left k),
    fun _ k => safe.sub_mem (e.right k) (f.right k),?_⟩
  intro p q u v a
  rw [LinearMap.sub_apply,LinearMap.sub_apply,sub_sub_sub_comm]
  exact away.sub_mem (e.congr u v a) (f.congr u v a)

theorem Compares.scale (e : Compares A B) (c : ℂ) : Compares (c • A) (c • B) := by
  refine ⟨fun _ k => safe.smul_mem _ (e.left k),fun _ k => safe.smul_mem _ (e.right k),?_⟩
  intro p q u v a
  rw [LinearMap.smul_apply,LinearMap.smul_apply,←smul_sub]
  exact away.smul_mem _ (e.congr u v a)

theorem Compares.mul (e : Compares A B) (f : Compares C D) : Compares (A*C) (B*D) :=
  ⟨fun _ k => e.left (f.left k),fun _ k => e.right (f.right k),
    fun _ _ u v h => e.congr (f.left u) (f.right v) (f.congr u v h)⟩

theorem Compares.bracket (e : Compares A B) (f : Compares C D) : Compares (br A C) (br B D) :=
  (e.mul f).sub (f.mul e)

def translate (A C : Op) (r : ℂ) := A + r • br A C + (r^2/2) • br (br A C) C

theorem Compares.twist (e : Compares A B) (f : Compares C D) (r : ℂ) :
    Compares (translate A C r) (translate B D r) :=
  (e.add ((e.bracket f).scale _)).add (((e.bracket f).bracket f).scale _)

#print axioms Compares.diff
#print axioms Compares.bracket
#print axioms Compares.twist

end TensorSeries
end Order

end ADM.Quantum.Response
