import OrdersNetworkExactFourTree
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! The labels need not live in a finite group. Separate every visible
walk through the last depth by reducing the free summand only. -/

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Balls
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {ω G : Type} [AddCommGroup G] {k r n N : ℕ}
namespace Retain

open scoped DirectSum

lemma distinguish [AddGroup.FG G] (T : Finset G) :
    ∃ (K : Type) (_ : AddCommGroup K) (_ : Fintype K) (π : G →+ K),
      Set.InjOn π (T : Set G) := by
  obtain ⟨d,ι,hi,p,hp,e,⟨E⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  let U := ⨁ i : ι, ZMod (p i ^ e i)
  have hne : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have : Finite U := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  let R := ↥T × ↥T × Fin d
  let f := fun z : R => ((E z.2.1.val).1 z.2.2 - (E z.1.val).1 z.2.2).natAbs
  let m := (∑ z, f z)+1
  let π : G →+ (Fin d → ZMod m) × U :=
    AddMonoidHom.mk' (fun x => (fun i => ((E x).1 i:ZMod m),(E x).2))
      (fun x y => by simp [funext_iff])
  have : NeZero m := ⟨Nat.succ_ne_zero _⟩
  refine ⟨_,inferInstance,Fintype.ofFinite _,π,?_⟩
  intro x hx y hy heq
  apply E.injective
  refine Prod.ext ?_ (congrArg (fun z : (Fin d → ZMod m) × U => z.2) heq)
  ext i
  have he : ((E x).1 i : ZMod m) = ((E y).1 i : ZMod m) := congrFun (congrArg Prod.fst heq) i
  by_contra hn
  have hd := Int.natAbs_le_of_dvd_ne_zero ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he)
    (sub_ne_zero.mpr (Ne.symm hn))
  rw [Int.natAbs_natCast] at hd
  have hb := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_univ (⟨x,hx⟩,⟨y,hy⟩,i))
  exact (Nat.not_succ_le_self _ (hd.trans hb))

lemma model (S : Finset G) (N : ℕ) :
    ∃ (K : Type) (_ : AddCommGroup K) (_ : Fintype K) (X : ↥S → K),
      Function.Injective X ∧
      (∀ u v : ↥S × ↥S, u.1.val - u.2.val = v.1.val - v.2.val →
        diff X X u = diff X X v) ∧
      ∀ k ≤ N, ∀ x y, walk X k x = walk X k y →
        walk (fun a : ↥S => a.val) k x = walk (fun a : ↥S => a.val) k y := by
  let U := AddSubgroup.closure (S : Set G)
  let Y : ↥S → U := fun i => ⟨_,AddSubgroup.subset_closure i.property⟩
  let T := (range (N+1)).biUnion (fun k => univ.image (walk Y k))
  have ht (k) (hk : k ≤ N) (x) : walk Y k x ∈ T :=
    mem_biUnion.mpr ⟨k,mem_range.mpr (by omega),mem_image_of_mem _ (mem_univ _)⟩
  obtain ⟨K,hK,hF,π,hπ⟩ := distinguish T
  refine ⟨K,hK,hF,π ∘ Y,?_,?_,?_⟩
  · intro i j h
    have he : Y i = Y j := hπ (ht 0 (by omega) i) (ht 0 (by omega) j) h
    exact Subtype.ext (congrArg (fun z : U => z.val) he)
  · intro u v h
    have he : Y u.1 - Y u.2 = Y v.1 - Y v.2 := Subtype.ext h
    simp only [diff,Function.comp_apply,← map_sub,he]
  · intro k hk x y he
    rw [← walk_map,Function.comp_apply,Function.comp_apply] at he
    have hxy := hπ (ht k hk x) (ht k hk y) he
    have e := congrArg U.subtype hxy
    exact (congrFun (walk_map Y U.subtype k) x).symm.trans
      (e.trans (congrFun (walk_map Y U.subtype k) y))

#print axioms model
end Retain
end Cyclic.Orders.NearFour.Exact
end
