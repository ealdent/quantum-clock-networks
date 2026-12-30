import ModularTime.RouteSlots

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}
  {A : Lab J H} {B : Lab J K}


variable {m n : ℕ}

theorem Moments.same_law (hm : Moments A B m) (nm : n < m)
    (a0 : ‖A.g‖ = 1) (b0 : ‖B.g‖ = 1)
    (p : Policy J n) (opt : variation A B p = limit m n) (h : History n) :
    ‖output A (itinerary p h) A.g‖^2 = ‖output B (itinerary p h) B.g‖^2 := by
  rw [variation_eq] at opt
  have d := hm.prefix_law nm a0 b0 _ opt h
  rw [(settings p _ _).1] at d
  exact d

theorem Moments.injective (hm : Moments A B m) (nm : n+1 < m)
    (mn : m < 2*(n+1)) (a0 : ‖A.g‖ = 1) (b0 : ‖B.g‖ = 1)
    (p : Policy J (n+1)) (opt : variation A B p = limit m (n+1)) :
    Function.Injective (fun h : History n => route p (Fin.cons true h)) := by
  intro h g e
  rw [variation_eq] at opt
  have d := hm.rigidity nm (by omega) a0 b0 _ opt
    (h := Fin.cons true h) (h' := Fin.cons true g) (by rw [decide_route,decide_route]; exact e)
  have eq := same_start (decideOn p (witness A B p)) (h := Fin.cons true h)
    (g := Fin.cons true g) rfl d
  exact (Fin.cons_inj.mp eq).2

open scoped Classical in
def schedules (p : Policy J n) := (univ.image (route p)).card

/-- N = n+1 prefix tests. Arbitrary adaptive policies at the exact
interior optimum must use at least 2^(N-1) complete setting sequences. -/
theorem Moments.schedule_count (hm : Moments A B m) (nm : n+1 < m)
    (mn : m < 2*(n+1)) (a0 : ‖A.g‖ = 1) (b0 : ‖B.g‖ = 1)
    (p : Policy J (n+1)) (opt : variation A B p = limit m (n+1)) :
    2^n ≤ schedules p := by
  classical
  have inj := hm.injective nm mn a0 b0 p opt
  have sub : (univ.image (fun h : History n => route p (Fin.cons true h))) ⊆
       univ.image (route p) := by
    intro s hs
    obtain ⟨h,_,rfl⟩ := mem_image.mp hs
    exact mem_image_of_mem _ (mem_univ _)
  have u := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ] at u
  simpa only [History,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,schedules] using u

theorem Moments.strict (hm : Moments A B m) (nm : n+1 < m)
    (mn : m < 2*(n+1)) (a0 : ‖A.g‖ = 1) (b0 : ‖B.g‖ = 1)
    (p : Policy J (n+1)) (small : schedules p < 2^n) :
    variation A B p < limit m (n+1) :=
  lt_of_le_of_ne (hm.adaptive a0 b0 p)
    (fun opt => small.not_ge (hm.schedule_count nm mn a0 b0 p opt))


end ModularTime.Horizon

