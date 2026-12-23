import OrdersVariableDefs
import OrdersMomentsRecover

/-! Coordinates on the upper face. Free steps are kept in increasing
order; the new base point is the vertex labelled by the fixed steps. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Moments Cube
open scoped Classical
set_option autoImplicit false
variable {k j : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V]

namespace Upper

def free (u : Word k) (hu : u.card = j) : Fin (k-j) ↪ Fin k :=
  (uᶜ.orderEmbOfFin (by rw [card_compl,Fintype.card_fin,hu])).toEmbedding

lemma free_map (u : Word k) (hu : u.card = j) :
    univ.map (free u hu) = uᶜ := Finset.map_orderEmbOfFin_univ _ _

lemma free_notMem (u : Word k) (hu : u.card = j) (i : Fin (k-j)) :
    free u hu i ∉ u :=
  mem_compl.mp (show free u hu i ∈ uᶜ by
    rw [← free_map u hu]; exact mem_map.mpr ⟨i,mem_univ _,rfl⟩)

def baseProj (u : Word k) (hu : u.card = j) (c : Params k H) : Params (k-j) H :=
  (c.1 ∘ free u hu,c.2)

omit [AddCommGroup H] in
lemma baseProj_surj (u : Word k) (hu : u.card = j) [Nonempty H] :
    Function.Surjective (baseProj u hu (H := H)) := by
  obtain ⟨x⟩ := ‹Nonempty H›
  intro y
  exact ⟨(Function.extend (free u hu) y.1 (fun _ => x),y.2),
    Prod.ext (funext (fun i => (free u hu).injective.extend_apply y.1 (fun _ => x) i)) rfl⟩

lemma pr_baseProj [Fintype H] (u : Word k) (hu : u.card = j) (P : Params (k-j) H → Prop) :
    pr (fun c => P (baseProj u hu c)) = pr P :=
  pr_hom (baseProj u hu) (fun _ _ => rfl) (baseProj_surj u hu) P

end Upper

def upperProj (u : Word k) (hu : u.card = j) (c : Params k H) : Params (k-j) H :=
  Upper.baseProj u hu (upper u c)

lemma pr_upperProj [Fintype H] (u : Word k) (hu : u.card = j) (P : Params (k-j) H → Prop) :
    pr (fun c => P (upperProj u hu c)) = pr P :=
  (pr_iso (translateEquiv u).symm (fun c => P (Upper.baseProj u hu c))).trans
    (Upper.pr_baseProj u hu P)

lemma slot_upperProj (u : Word k) (hu : u.card = j) (w : Word (k-j)) (c : Params k H) :
    slot w (upperProj u hu c) = slot (w.map (Upper.free u hu)) (upper u c) := by
  simp only [slot_eq,upperProj,Upper.baseProj,upper,Function.comp_apply,sum_map]

lemma face_upperProj (u : Word k) (hu : u.card = j) (f : H → V) (c : Params k H) :
    Moments.face u f c = sign u • alt (fun w => f (slot w (upperProj u hu c))) := by
  rw [Moments.face,diff,← Upper.free_map u hu,signed_map,signed_full]
  simp only [slot_upperProj]

structure UpperResult [Fintype H] (B : Balls V) (D : ℕ)
    (a : Word k → Params k H → V) (j : ℕ) (η : ℝ) (R : Params (k-j) H → V) : Prop where
  source : ∃ u : Word k, u.card = j ∧ ∀ x, ∃ c, R x = sign u • a u c
  split : ∀ i, pr (fun z : Params (k-j) H × H =>
    ¬B.near D (R (grow i z.1 z.2) - R z.1 - R (tail i z.1 z.2))) ≤ η
  perm : ∀ σ : Equiv.Perm (Fin (k-j)), pr (fun c : Params (k-j) H =>
    ¬B.near D (R (c.1 ∘ σ,c.2) - R c)) ≤ η
  compare : ∀ u : Word k, ∀ hu : u.card = j, pr (fun c =>
    ¬B.near D (a u c - sign u • R (upperProj u hu c))) ≤ η

#print axioms pr_upperProj
#print axioms face_upperProj
end Cyclic.Orders.Agreement
end
