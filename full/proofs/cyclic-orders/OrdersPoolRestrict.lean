import OrdersPoolFinite
import OrdersResponseScalar
import Mathlib.Algebra.Module.ZMod

/-! A finite family of private boxes in a group of exponent p
is contained in a finite subgroup. The ambient target can have
arbitrary cardinality. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pool
open Finset
open NearFour (convPow pinsker)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {G : Type} [AddCommGroup G]
open Denom.Exact (IBox ev)
variable {p d n : ℕ} [Fact (Nat.Prime p)] {I : Type} [Fintype I]

theorem finite_module {K : Type} [Field K] [Fintype K] [Module K G] (P : I → Fin d → G) :
    ∃ (H : AddSubgroup G) (_ : Fintype H) (Q : I → Fin d → H), ∀ i j, ↑(Q i j) = P i j := by
  let q := Function.uncurry P
  let T := Fintype.linearCombination K q
  let H := T.toAddMonoidHom.range
  have hf : Set.Finite (H : Set G) := Set.finite_range T.toAddMonoidHom
  let _ : Fintype H := hf.fintype
  have h (i j) : P i j ∈ H := by
    refine ⟨Pi.single (i,j) 1,?_⟩
    change T (Pi.single (i,j) 1) = _
    simp [T,Fintype.linearCombination_apply,Pi.single_apply,ite_smul,q,Function.uncurry]
  exact ⟨H,inferInstance,fun i j => ⟨_,h i j⟩,fun _ _ => rfl⟩

theorem finite_range (hp : ∀ g : G, p • g = 0) (P : I → Fin d → G) :
    ∃ (H : AddSubgroup G) (_ : Fintype H) (Q : I → Fin d → H), ∀ i j, ↑(Q i j) = P i j := by
  let _ : Module (ZMod p) G := AddCommGroup.zmodModule hp
  exact finite_module (K:=ZMod p) P

lemma word_in (H : AddSubgroup G) {Q : Fin d → H} {P : Fin d → G}
    (h : ∀ i, ↑(Q i) = P i) {x : G} (hx : IBox n P x) :
    ∃ v : H, ↑v = x ∧ IBox n Q v := by
  obtain ⟨z,hz,rfl⟩ := hx
  refine ⟨ev Q z,?_,z,hz,rfl⟩
  change H.subtype (ev Q z) = _
  simp only [ev,map_sum,map_zsmul,AddSubgroup.subtype_apply,h]

lemma lift_word (H : AddSubgroup G) {S : Finset H} {v : G}
    (hv : Inside (S.image H.subtype) n v) :
    ∃ x : H, H.subtype x = v ∧ Inside S n x := by
  obtain ⟨k,f,c,hf,hc,rfl⟩ := hv
  choose g hg he using fun j => mem_image.mp (hf j)
  exact ⟨∑ i, c i • g i,by simp only [map_sum,map_zsmul,he],k,g,c,hg,hc,rfl⟩

#print axioms finite_range
end Cyclic.Orders.Joint.Pool
end
