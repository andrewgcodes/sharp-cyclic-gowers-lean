import OrdersGowersCollision
import OrdersGowersFaces

/-!
Match the leading coefficients one at a time. The first Cauchy--Schwarz
step resamples an unused direction. A second one resamples one of the two
bases, with the new pair inheriting every previously matched label.
There is no bound on the number of possible values of a label.
-/
noncomputable section
namespace Cyclic.Orders.Completion
open Finset Sharp
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k n : ℕ} {H V : Type} [AddCommGroup H] [AddCommGroup V]

open Cube (pr)

abbrev Pairs (d : ℕ) (H : Type) := (Fin d → H) × H × H

def matching (E : Params d H → Prop) (q : H → V) (T : Finset (Word d)) (z : Pairs d H) :=
  E (z.1,z.2.1) ∧ E (z.1,z.2.2) ∧ ∀ s ∈ T, face q s z.1 z.2.1 = face q s z.1 z.2.2

def witness (E : Params d H → Prop) (q : H → V) (T : Finset (Word d)) (s : Word d)
    (z : Pairs d H) (a : H) := matching E q T z ∧ face q s z.1 z.2.2 = face q s z.1 a

def moveStep (i : Fin d) : H →+ Pairs d H :=
  AddMonoidHom.mk' (fun u => (Pi.single i u,0,0)) (by
    intro u v
    simp only [Pi.single_add,Prod.mk_add_mk,add_zero])

def moveBase (d : ℕ) (H : Type) [AddCommGroup H] : H →+ Pairs d H × H :=
  AddMonoidHom.mk' (fun u => ((0,0,u),0)) (by intro u v; simp [Prod.mk_add_mk])

def reorder (d : ℕ) (H : Type) : (Pairs d H × H) × H ≃ Pairs d H × H × H where
  toFun := fun ⟨⟨⟨h,x,y⟩,a⟩,b⟩ => ((h,y,b),x,a)
  invFun := fun ⟨⟨h,y,b⟩,x,a⟩ => (((h,x,y),a),b)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

variable {E : Params d H → Prop} {A : H → Prop} {q : H → V} {s : Word d}

lemma match_witness (hE : ∀ z, E z → full k A q z) {i : Fin d} (hi : i ∉ s)
    (hs : k ≤ s.card+1) (T : Finset (Word d)) (z : Pairs d H) (u : H)
    (hz : matching E q T z) (hu : matching E q T (z+moveStep i u)) :
    witness E q T s z (z.2.2 + z.1 i + u) := by
  have he : E (z.1+Pi.single i u,z.2.2) := by
    simpa only [moveStep,AddMonoidHom.coe_mk,AddMonoidHom.mk'_apply,Prod.fst_add,
      Prod.snd_add,add_zero] using hu.2.1
  have hp := parallel hi hs (hE _ he)
  rw [face_single _ hi,face_single _ hi,Pi.add_apply,Pi.single_eq_same,← add_assoc] at hp
  exact ⟨hz,hp⟩

lemma witness_match (T : Finset (Word d)) (z : Pairs d H × H) (u : H)
    (hz : witness E q T s z.1 z.2)
    (hu : witness E q T s (z+moveBase d H u).1 (z+moveBase d H u).2) :
    matching E q (insert s T) (z.1.1,z.1.2.2,z.1.2.2+u) := by
  have hy : witness E q T s (z.1.1,z.1.2.1,z.1.2.2+u) z.2 := by
    change witness E q T s (z.1.1+0,z.1.2.1+0,z.1.2.2+u) (z.2+0) at hu
    simpa only [add_zero] using hu
  refine ⟨hz.1.2.1,hy.1.2.1,fun t ht => ?_⟩
  rcases mem_insert.mp ht with rfl|ht
  · exact hz.2.trans hy.2.symm
  · exact (hz.1.2.2 _ ht).symm.trans (hy.1.2.2 _ ht)

variable [Fintype H]

theorem match_one (hE : ∀ z, E z → full k A q z) {i : Fin d} (hi : i ∉ s)
    (hs : k ≤ s.card+1) (T : Finset (Word d)) :
    (pr (matching E q T))^4 ≤ pr (matching E q (insert s T)) := by
  have h₁ := slide_sq (matching E q T) (moveStep i) (witness E q T s)
    (fun z => z.2.2 + z.1 i) (match_witness hE hi hs T)
  have h₂ := slide_sq (fun z : Pairs d H × H => witness E q T s z.1 z.2)
    (moveBase d H) (fun z b => matching E q (insert s T) (z.1.1,z.1.2.2,b))
    (fun z => z.1.2.2) (witness_match T)
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) h₁ 2).trans
  apply h₂.trans_eq
  exact (iso (reorder d H) (fun z => matching E q (insert s T) z.1)).trans
    (Cube.pr_pad _ _)

#print axioms match_one

end Cyclic.Orders.Completion
end
