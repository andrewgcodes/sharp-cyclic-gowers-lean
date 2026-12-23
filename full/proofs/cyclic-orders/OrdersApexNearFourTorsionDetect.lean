import OrdersNearFourDefs
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! Keep the torsion summand intact and reduce the free summand
modulo a single integer larger than every tested coordinate. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset
open scoped Classical DirectSum
set_option autoImplicit false

theorem finite_detect {G : Type} [AddCommGroup G] [Module.Finite ℤ G] (S : Finset G) :
    ∃ (K : Type) (_ : AddCommGroup K) (_ : Fintype K) (f : G →+ K),
      ∀ x ∈ S, f x = 0 → x = 0 := by
  have : AddGroup.FG G := Module.Finite.iff_addGroup_fg.mp inferInstance
  obtain ⟨n,ι,hi,p,hp,e,⟨E⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  let T := ⨁ i : ι, ZMod (p i ^ e i)
  have hne : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have : Finite T := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  let M := (S.sup fun x => univ.sup fun j => ((E x).1 j).natAbs) + 1
  let _ : NeZero M := ⟨Nat.succ_ne_zero _⟩
  let K := (Fin n → ZMod M) × T
  let f : G →+ K :=
    { toFun := fun x => (fun i => ((E x).1 i : ZMod M), (E x).2)
      map_zero' := by ext <;> simp
      map_add' := by intro x y; ext <;> simp [K,T] }
  refine ⟨K,inferInstance,Fintype.ofFinite K,f,?_⟩
  intro x hx hz
  apply E.injective
  rw [map_zero]
  have h₂ : (f x).2 = (0:K).2 := congrArg Prod.snd hz
  refine Prod.ext ?_ h₂
  apply Finsupp.ext
  intro i
  have he : ((E x).1 i : ZMod M) = 0 := congrFun (congrArg Prod.fst hz) i
  have hd : M ∣ ((E x).1 i).natAbs := by
    simpa only [Int.natAbs_natCast] using
      Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he)
  have hlt : ((E x).1 i).natAbs < M := by
    apply Nat.lt_succ_of_le
    exact le_sup_of_le hx (le_sup (f := fun j => ((E x).1 j).natAbs) (mem_univ i))
  change (E x).1 i = 0
  by_contra h
  exact hlt.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr h) hd)

#print axioms finite_detect
end Cyclic.Orders.NearFour
end
