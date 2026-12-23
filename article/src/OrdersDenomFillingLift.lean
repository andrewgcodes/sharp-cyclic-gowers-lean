import OrdersDenomFillingProjection

/-! Use one free coordinate for each base and each step. This imposes
all parallelogram relations identically. The additional matrix rows
identify occurrences of the same vertex, including repetitions
inside one cube. -/

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Moments
open scoped Classical BigOperators
set_option autoImplicit false
variable {k u t a b p d N D : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]

namespace Filling

variable {Y : Type} [AddCommGroup Y]

def mapCube (f : H →+ Y) (c : Params k H) : Params k Y := (f ∘ c.1,f c.2)

lemma map_slot (f : H →+ Y) (c : Params k H) (w : Word k) :
    slot w (mapCube f c) = f (slot w c) := by
  simp only [slot_eq,mapCube,Function.comp_apply,map_add,map_sum]

lemma map_grow (f : H →+ Y) (c : Params k H) (i : Fin k) (y : H) :
    mapCube f (grow i c y) = grow i (mapCube f c) (f y) := by
  refine Prod.ext ?_ rfl
  funext j
  by_cases h : j = i <;> simp [mapCube,grow,pin,h]

lemma map_tail (f : H →+ Y) (c : Params k H) (i : Fin k) (y : H) :
    mapCube f (tail i c y) = tail i (mapCube f c) (f y) := by
  apply Prod.ext
  · funext j
    by_cases h : j = i <;> simp [mapCube,Moments.tail,h]
  exact map_add f _ _

abbrev size (k u : ℕ) := u*(k+1)

def unit (i : Fin u) (j : Fin (k+1)) : Z (size k u) :=
  Pi.single (finProdFinEquiv (i,j)) 1

def free (k : ℕ) (i : Fin u) : Params k (Z (size k u)) :=
  (fun j => unit i j.succ,unit i 0)

theorem small_unit (i : Fin u) (j : Fin (k+1)) (l : Fin (size k u)) :
    (unit i j l).natAbs ≤ 1 := by
  by_cases h : l = finProdFinEquiv (i,j) <;> simp [unit,h]

theorem small_slot (i : Fin u) (w : Word k) (l : Fin (size k u)) :
    (slot w (free k i) l).natAbs ≤ k+1 := by
  rw [slot_eq,Pi.add_apply,Finset.sum_apply]
  apply (Int.natAbs_add_le _ _).trans
  have he := @card_le_univ (Fin k) _ w
  rw [Fintype.card_fin] at he
  apply (Nat.add_le_add (small_unit i (0 : Fin (k+1)) l)
    ((Int.natAbs_sum_le _ _).trans (sum_le_sum fun j _ => small_unit i j.succ l))).trans
  simpa using (show 1 + w.card ≤ k+1 by omega)

def column (c : Fin u → Params k H) (j : Fin (size k u)) : H :=
  let p := (finProdFinEquiv (m:=u) (n:=k+1)).symm j
  Fin.cons (α := fun _ => H) (c p.1).2 (c p.1).1 p.2

def realize (c : Fin u → Params k H) : Z (size k u) →+ H :=
  (Fintype.linearCombination ℤ (column c)).toAddMonoidHom

lemma realize_unit (c : Fin u → Params k H) (i : Fin u) (j : Fin (k+1)) :
    realize c (unit i j) = Fin.cons (α := fun _ => H) (c i).2 (c i).1 j := by
  change Fintype.linearCombination ℤ (column c) (unit i j) = _
  simp [Fintype.linearCombination_apply,unit,Pi.single_apply,ite_smul]
  unfold column
  rw [Equiv.symm_apply_apply]

lemma realize_free (c : Fin u → Params k H) (i : Fin u) :
    mapCube (realize c) (free k i) = c i := by
  apply Prod.ext
  · funext j
    exact (realize_unit c i j.succ).trans (Fin.cons_succ _ _ _)
  exact (realize_unit c i 0).trans (Fin.cons_zero ..)

abbrev Places (k u : ℕ) := Fin u × Word k

def value (c : Fin u → Params k H) (v : Places k u) := slot v.2 (c v.1)

abbrev Relations (c : Fin u → Params k H) :=
  {w : Places k u × Places k u // value c w.1 = value c w.2}

def row (c : Fin u → Params k H) (w : Relations c) : Z (size k u) :=
  value (free k) w.val.1 - value (free k) w.val.2

lemma row_zero (c : Fin u → Params k H) (w : Relations c) :
    realize c (row c w) = 0 := by
  rw [row,map_sub,value,value,← map_slot,← map_slot,realize_free,realize_free,sub_eq_zero]
  exact w.property

def budget (k t : ℕ) := (t+2)*(k+1)

theorem row_bound (c : Fin u → Params k H) (w : Relations c) (l : Fin (size k u)) :
    (row c w l).natAbs ≤ 2^(budget k t) := by
  have h : k+1+(k+1) ≤ budget k t := by unfold budget; nlinarith
  rw [row,Pi.sub_apply]
  exact (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add
    (small_slot _ _ l) (small_slot _ _ l)).trans (h.trans Nat.lt_two_pow_self.le))

theorem lattice_lift [Fact (Nat.Prime p)] (hp : 2^((budget k t)^5) < p)
    (hu : u ≤ t) (c : Fin u → Params k (Domain p a b)) :
    ∃ (g : Fin u → Params k (Z (size k u))) (L : Z (size k u) →+ Domain p a b),
      (∀ i j, ((g i).2 j).natAbs ≤ 2^((budget k t)^5)) ∧
      (∀ i l j, ((g i).1 l j).natAbs ≤ 2^((budget k t)^5)) ∧
      (∀ i, mapCube L (g i) = c i) ∧
      ∀ v w, value c v = value c w → value g v = value g w := by
  have hN : 2 ≤ budget k t := by unfold budget; nlinarith
  have hd : size k u ≤ budget k t := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨T,L,hT,hz,he⟩ := lift_relations hN hd hp (row c) (row_bound c) (realize c) (row_zero c)
  refine ⟨fun i => mapCube T (free k i),L,fun i j => hT _ _,fun i l j => hT _ _,?_,?_⟩
  · intro i
    rw [← realize_free c i]
    apply Prod.ext
    · funext l; exact he _
    exact he _
  intro v w hvw
  have hh := hz ⟨(v,w),hvw⟩
  rw [row,map_sub,sub_eq_zero] at hh
  rw [value,value,map_slot,map_slot]
  exact hh

#print axioms lattice_lift
end Filling
end Cyclic.Orders.Agreement
end
