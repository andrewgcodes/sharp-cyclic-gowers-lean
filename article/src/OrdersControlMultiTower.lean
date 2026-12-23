import OrdersControlMultiPack

/-! Iterating the one-variable suspension. A weight-one coordinate
remains a single coordinate through every stage. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Multi
open Nil Finset
open scoped Classical
set_option autoImplicit false
variable {a b d k m : ℕ} {G : Model d}

open Period

structure Tower (G : Model d) (b : ℕ) (T : Model m) where
  time : Vec m → Vec b
  ev : Vec m → Vec b → Vec d
  clock_coord : ∀ i, ∃ j, T.w j = 1 ∧ ∀ y, time y i = y j
  first : ∀ i, G.w i = 1 → ∃ j, T.w j = 1 ∧ ∀ y t, ev y t i = y j
  form : ∀ i, Bin.Form T (G.w i) (fun x => ev x 0 i)
  add : ∀ x y, time (T.mul x y) = time x + time y
  prod : ∀ x y t, ev (T.mul x y) t = G.mul (ev x (t + time y)) (ev y t)
  ext : ∀ {x y}, time x = time y → (∀ t, ev x t = ev y t) → x = y
  lattice : ∀ x, integral x ↔ integral (time x) ∧ ∀ t, integral t → integral (ev x t)
  build : ∀ s p, Multi.Lower G p → ∃ y, time y = s ∧ ∀ t, ev y t = p t

namespace Tower
variable {T : Model m}

def base (G : Model d) : Tower G 0 G where
  time _ := 0
  ev x _ := x
  clock_coord i := Fin.elim0 i
  first i hi := ⟨i,hi,fun _ _ => rfl⟩
  form i := Bin.Form.variable_at _ i
  add _ _ := (zero_add _).symm
  prod _ _ _ := rfl
  ext _ h := h 0
  lattice _ := ⟨fun h => ⟨integral_zero,fun _ _ => h⟩, fun h => h.2 0 integral_zero⟩
  build _ p _ := ⟨p 0,Subsingleton.elim _ _,fun _ => congrArg p (Subsingleton.elim _ _)⟩

variable (U : Tower (H G) b T)
def newTime (y : Vec m) := push (tick G (U.ev y 0)) (U.time y)
def newEv (y : Vec m) (t : Vec (b+1)) := atTime G (U.ev y (Fin.tail t)) (t 0)

lemma wt_clock (G : Model d) : (H G).w (key G none) = 1 := (weight_key G _).trans rfl

lemma constant_tick (y : Vec m) (t : Vec b) : tick G (U.ev y t) = tick G (U.ev y 0) := by
  obtain ⟨j,_,hj⟩ := U.first _ (wt_clock G)
  rw [tick_eq,tick_eq,hj,hj]

lemma time_coord (i : Fin (b+1)) : ∃ j, T.w j = 1 ∧ ∀ y, U.newTime y i = y j := by
  cases i using Fin.cases with
  | zero =>
    obtain ⟨j,hj,h⟩ := U.first _ (wt_clock G)
    exact ⟨j,hj,fun y => by rw [newTime,push_zero,tick_eq,h]⟩
  | succ i => simpa only [newTime,push_succ] using! U.clock_coord i

lemma ev_first (i : Fin d) (hi : G.w i = 1) :
    ∃ j, T.w j = 1 ∧ ∀ y t, U.newEv y t i = y j := by
  obtain ⟨j,hj,h⟩ := U.first _ ((ind_weight G i).trans hi)
  exact ⟨j,hj,fun y t => by rw [newEv,time_one G i hi,h]⟩

lemma ev_form (i : Fin d) : Bin.Form T (G.w i) (fun y => U.newEv y 0 i) := by
  have he := (raw G).encode_deg (graded T) (p := fun y => U.ev y 0) U.form (ind G i)
  change Bin.Form T ((H G).w (ind G i)) _ at he
  rw [ind_weight] at he
  simpa only [newEv,Pi.zero_apply,show Fin.tail (0 : Vec (b+1)) = 0 from rfl,time_zero]
    using! he

lemma time_add (x y : Vec m) : U.newTime (T.mul x y) = U.newTime x + U.newTime y := by
  rw [newTime,U.prod,tick_mul,U.constant_tick x,U.add,push_add]
  rfl

lemma ev_prod (x y : Vec m) (t : Vec (b+1)) :
    U.newEv (T.mul x y) t = G.mul (U.newEv x (t + U.newTime y)) (U.newEv y t) := by
  have e : Fin.tail (t + U.newTime y) = Fin.tail t + U.time y := by
    ext i
    simp [Fin.tail,newTime]
  rw [newEv,U.prod,atTime_mul,U.constant_tick y,newEv,e,Pi.add_apply,newTime,push_zero]
  rfl

lemma eval_push (y : Vec m) (s : ℝ) (t : Vec b) :
    U.newEv y (push s t) = atTime G (U.ev y t) s := by
  rw [newEv,push_zero,show Fin.tail (push s t) = t from funext (push_succ _ _)]

lemma new_ext {x y : Vec m} (ht : U.newTime x = U.newTime y)
    (he : ∀ t, U.newEv x t = U.newEv y t) : x = y := by
  refine U.ext (funext fun i => ?_) (fun t => ext_ordered G ?_ (fun s => ?_))
  · simpa only [newTime,push_succ] using congrFun ht i.succ
  · rw [U.constant_tick,U.constant_tick y]
    simpa only [newTime,push_zero] using congrFun ht 0
  · simpa only [eval_push] using he (push s t)

lemma new_lattice (x : Vec m) :
    integral x ↔ integral (U.newTime x) ∧ ∀ t, integral t → integral (U.newEv x t) := by
  rw [U.lattice]
  constructor
  · rintro ⟨hx,he⟩
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => simpa only [newTime,push_zero] using tick_int G (he 0 integral_zero)
      | succ i => simpa only [newTime,push_succ] using hx i
    intro t ht
    obtain ⟨n,hn⟩ := ht 0
    rw [newEv,hn]
    exact atTime_int G (he _ (fun i => ht i.succ)) _
  rintro ⟨hx,he⟩
  refine ⟨fun i => ?_,fun t ht => (time_int_iff G _).mpr ⟨?_, fun n => ?_⟩⟩
  · simpa only [newTime,push_succ] using hx i.succ
  · rw [U.constant_tick]
    simpa only [newTime,push_zero] using hx 0
  rw [← U.eval_push]
  apply he
  intro i
  cases i using Fin.cases with
  | zero => exact ⟨n,push_zero _ _⟩
  | succ i => simpa only [push_succ] using! ht i

lemma new_build (s : Vec (b+1)) (p : Vec (b+1) → Vec d) (hp : Multi.Lower G p) :
    ∃ y, U.newTime y = s ∧ ∀ t, U.newEv y t = p t := by
  obtain ⟨y,hy,he⟩ := U.build (Fin.tail s) _ (bundle_lower hp (s 0))
  exact ⟨y,by rw [newTime,he,bundle_tick,hy,push_tail],
    fun t => by rw [newEv,he,bundle_at hp,push_tail]⟩

def next : Tower G (b+1) T where
  time := U.newTime
  ev := U.newEv
  clock_coord := U.time_coord
  first := U.ev_first
  form := U.ev_form
  add := U.time_add
  prod := U.ev_prod
  ext := U.new_ext
  lattice := U.new_lattice
  build := U.new_build

#print axioms next
end Tower
end Cyclic.Orders.Agreement.Multi
end
