import OrdersCoordDefs

/-! The signed-coordinate rule for observing slots and complements
of triples. All equations hold in the original additive group. -/
noncomputable section
namespace Cyclic.Orders.Root
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d : ℕ} {H : Type} [AddCommGroup H]

lemma coset_eq {A : Type} [AddCommGroup A] {K : AddSubgroup A} {x y : A} :
    coset K x = coset K y ↔ x-y ∈ K := by
  constructor
  · intro he
    change y ∈ coset K x
    rw [he]
    exact (show y-y ∈ K by simp)
  intro h
  ext t
  change x-t ∈ K ↔ y-t ∈ K
  exact ⟨fun g => by simpa only [sub_sub_sub_cancel_left] using K.sub_mem g h,
    fun g => by simpa only [sub_add_sub_cancel] using K.add_mem h g⟩

lemma coset_mono {A : Type} [AddCommGroup A] {K L : AddSubgroup A} (h : K ≤ L) (x y : A) :
    coset K x = coset K y → coset L x = coset L y :=
  fun he => coset_eq.mpr (h (coset_eq.mp he))

lemma F_eq {a b : Index d} {s : Bool} {x y : Params d H} :
    F a b s x = F a b s y ↔ ∃ t : H, dir a b s t = x-y := coset_eq

lemma slot_sub (w : Word d) (x y : Params d H) :
    slot w (x-y) = slot w x - slot w y := by
  simp only [slot,Gowers.vertex,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,sum_sub_distrib]
  abel

lemma slot_add (w : Word d) (x y : Params d H) :
    slot w (x+y) = slot w x + slot w y := by
  simp only [slot,Gowers.vertex,Prod.fst_add,Prod.snd_add,Pi.add_apply,sum_add_distrib]
  abel

lemma slot_P (w : Word d) (i : Index d) (t : H) :
    slot w (P i t) = if sign w i then t else 0 := by
  cases i using Fin.cases with
  | zero => simp [slot,Gowers.vertex,P,sign]
  | succ j => simp [slot,Gowers.vertex,P,sign,Pi.single_apply]

lemma slot_dir (w : Word d) (a b : Index d) (s : Bool)
    (hs : s ≠ decide (sign w a = sign w b)) (t : H) :
    slot w (dir a b s t) = 0 := by
  have he : sign w 0 = true := rfl
  cases s <;> cases ha : sign w a <;> cases hb : sign w b <;>
    simp [dir,slot_sub,slot_add,slot_P,ha,hb,he] at hs ⊢

theorem slot_factor (w : Word d) (a b : Index d) (s : Bool)
    (hs : s ≠ decide (sign w a = sign w b)) (x y : Params d H) :
    F a b s x = F a b s y → slot w x = slot w y := by
  intro h
  obtain ⟨t,ht⟩ := F_eq.mp h
  rw [← sub_eq_zero,← slot_sub,← ht,slot_dir w a b s hs]

lemma z_sub (x y : Params d H) (i : Index d) : z (x-y) i = z x i - z y i := by
  apply eq_sub_of_add_eq
  rw [← z_add,sub_add_cancel]

lemma z_P (i j : Index d) (t : H) :
    z (P i t) j = (if j = i then t else 0) + (if j = 0 then t else 0) := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [z,P,Pi.single_apply]
  exact fun h => (Fin.succ_ne_zero _ h.symm).elim

lemma z_dir {i j k : Index d} (ki : k ≠ i) (kj : k ≠ j) (s : Bool) (t : H) :
    z (dir i j s t) k = 0 := by
  cases s <;> simp [dir,z_add,z_sub,z_P,ki,kj]

theorem triple_factor (a b c i j : Index d) (s : Bool)
    (hi : i = a ∨ i = b ∨ i = c) (hj : j = a ∨ j = b ∨ j = c) (x y : Params d H) :
    F i j s x = F i j s y → T a b c x = T a b c y := by
  intro h
  obtain ⟨t,ht⟩ := F_eq.mp h
  apply coset_eq.mpr
  rw [← ht]
  intro k ka kb kc
  exact z_dir (by rcases hi with h|h|h <;> subst i <;> assumption)
    (by rcases hj with h|h|h <;> subst j <;> assumption) _ _

#print axioms slot_factor
#print axioms triple_factor
end Cyclic.Orders.Root
