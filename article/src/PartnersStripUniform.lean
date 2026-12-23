import PartnersStripRare
import PartnersSampling

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners.Strip
open Counting Cube
set_option autoImplicit false

variable {G : Type} [AddCommGroup G] [Fintype G] {V : Type} [AddCommGroup V]
  {a b d k l m n p : ℕ} {f g : G → ℝ} {B U : G → G → ℝ}
  {F R : Finset (G → ℝ)} {D : Finset ℝ} {T : G → Finset ℝ}
  {P : Fin d → G → ℝ} {ω : G → G → Fin d → ℤ} {ψ : G → Fin d → ℚ}


theorem pr_pull {Y : Type} [Fintype Y] [AddCommGroup Y] (φ : G →+ Y)
    (hs : Function.Surjective φ) (P : Y → Prop) :
    pr (fun z => P (φ z)) = pr P := by
  have h₁ (u : Y) : pr (fun x => P (φ x + u)) = pr (fun x => P (φ x)) := by
    obtain ⟨v,rfl⟩ := hs u
    simp_rw [← map_add]
    exact pr_shift (fun x => P (φ x)) v
  have h := (pr_pair (fun x u => P (φ x + u))).symm.trans (pr_pair_rev (fun x u => P (φ x + u)))
  simp only [pr_add,h₁,Law.avg_const] at h
  exact h.symm

theorem pr_offset {Y : Type} [Fintype Y] [AddCommGroup Y] (φ : G →+ Y)
    (hs : Function.Surjective φ) (P : Y × Y → Prop) (v : G → G → G) :
    pr (fun z : Box G => P (φ (z.1 + v z.2.2.1 z.2.2.2), φ z.2.1)) = pr P := by
  let e : (G × G) × G × G ≃ Box G :=
    { toFun := fun z => (z.1.1 - v z.2.1 z.2.2,z.1.2,z.2)
      invFun := fun z => ((z.1 + v z.2.2.1 z.2.2.2,z.2.1),z.2.2)
      left_inv := by rintro ⟨⟨x,a⟩,b,c⟩; simp
      right_inv := by rintro ⟨x,a,b,c⟩; simp }
  rw [← reparam e]
  simp only [e,Equiv.coe_fn_mk,sub_add_cancel]
  have h : Function.Surjective (φ.prodMap φ) := by
    rintro ⟨u,v⟩
    obtain ⟨x,rfl⟩ := hs u
    obtain ⟨y,rfl⟩ := hs v
    exact ⟨(x,y),rfl⟩
  exact (pr_pad (fun z => P (φ.prodMap φ z)) (G × G)).trans (pr_pull _ h P)

def four (P : G × G → Prop) (z : Box G) :=
  P (z.1,z.2.1) ∧ P (z.1+z.2.2.1,z.2.1) ∧ P (z.1+z.2.2.2,z.2.1) ∧
    P (z.1+z.2.2.1+z.2.2.2,z.2.1)

theorem four_fail {Y : Type} [Fintype Y] [AddCommGroup Y] (φ : G →+ Y)
    (hs : Function.Surjective φ) (P : Y × Y → Prop) (hp : pr (fun v => ¬ P v) ≤ ε) :
    pr (fun z : Box G => ¬ four (fun u => P (φ u.1,φ u.2)) z) ≤ 4*ε := by
  let bad := fun (v : G → G → G) (z : Box G) => ¬ P (φ (z.1+v z.2.2.1 z.2.2.2), φ z.2.1)
  have h (v) : pr (bad v) ≤ ε := (pr_offset φ hs (fun u => ¬ P u) v).le.trans hp
  have h₂ (v : G → G → G) (w : G → G → G) :
      pr (fun z => bad v z ∨ bad w z) ≤ ε+ε :=
    (union_bound _ _).trans (add_le_add (h _) (h _))
  apply le_trans _ (((union_bound _ _).trans (add_le_add
    (h₂ (fun _ _ => 0) (fun b _ => b)) (h₂ (fun _ c => c) (fun b c => b+c)))).trans_eq
    (show ε+ε+(ε+ε) = 4*ε by ring))
  apply pr_mono
  intro z
  simp only [bad,four,add_zero,add_assoc]
  tauto

omit [Fintype G] in
lemma swap_delta (f : G → ℝ) (x a b c : G) :
    delta f (x,a,b,c) = delta f (x,b,a,c) := by
  rw [delta_planes,delta_planes]
  unfold plane
  rw [show x+a+b=x+b+a by abel]
  abel

lemma second_failure (f : G → ℝ) (D : G → Finset ℝ)
    (h : pr (fun z : Box G => delta f z ∉ D z.2.1) ≤ 4*ε) :
    pr (fun z : Box G => delta f z ∉ D z.2.2.1) ≤ 4*ε := by
  let e : Box G ≃ Box G :=
    { toFun := fun z => (z.1,z.2.2.1,z.2.1,z.2.2.2)
      invFun := fun z => (z.1,z.2.2.1,z.2.1,z.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← pr_equiv e] at h
  apply le_trans _ h
  apply pr_mono
  rintro ⟨x,a,b,c⟩ h
  change delta f (x,b,a,c) ∉ D b
  rw [swap_delta]
  exact h

#print axioms four_fail
#print axioms second_failure

end Cyclic.Partners.Strip
end
