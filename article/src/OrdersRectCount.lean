import SharpGowersPeaks
import PartnersSampling

/-! Simultaneous rectangle counts by successive resampling. At a new role
we may hold all old replicas fixed and require the strengthened event
at all four corners. Thus no exceptional-fibre estimates are needed. -/
noncomputable section
namespace Cyclic.Orders.Rect
open Cube Sharp Sharp.Select Partners
open scoped Classical
set_option autoImplicit false

abbrev Tri (H : Type) := H × H × H
abbrev Pair (H : Type) := H × H
abbrev Samples (H : Type) := Pair H × Pair H × Pair H
abbrev Box (H : Type) := Tri H × Samples H

variable {H I J : Type} [AddCommGroup H] [Fintype H] [Fintype I] [Nonempty I]
  [Fintype J] [Nonempty J]

def rot : Tri H ≃ Tri H where
  toFun t := (t.2.1,t.2.2,t.1)
  invFun t := (t.2.2,t.1,t.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def partner (t : Tri H) (w : H) : Tri H := (t.1,w,t.2.1+t.2.2-w)
def fresh (t : Tri H) (a : H) : Tri H := (a,t.2)
def corners (P : Tri H → Prop) (t : Tri H) (u : Pair H) :=
  P t ∧ P (partner t u.2) ∧ P (fresh t u.1) ∧ P (partner (fresh t u.1) u.2)

def allCorners (P : Tri H → Prop) (z : Box H) :=
  corners P z.1 z.2.1 ∧
  corners (P ∘ rot.symm) (rot z.1) z.2.2.1 ∧
  corners (P ∘ rot) (rot.symm z.1) z.2.2.2

lemma resample (P : I → Prop) (e : I ≃ J × H) :
    pr P ^ 2 ≤ pr (fun z : I × H => P z.1 ∧ P (e.symm ((e z.1).1,z.2))) := by
  let g : J × H × H ≃ I × H :=
    (Equiv.prodAssoc J H H).symm.trans (Equiv.prodCongr e.symm (Equiv.refl H))
  rw [← reparam e.symm P, ← reparam g (fun z : I × H => P z.1 ∧ P (e.symm ((e z.1).1,z.2)))]
  simpa [g] using collision (fun j h => P (e.symm (j,h)))

def rePair (o : Tri H ≃ Tri H) : Tri H × I ≃ ((H × H) × I) × H where
  toFun z := ((((o z.1).1,(o z.1).2.2+(o z.1).2.1),z.2),(o z.1).2.1)
  invFun z := (o.symm (z.1.1.1,z.2,z.1.1.2-z.2),z.1.2)
  left_inv z := by simp
  right_inv z := by simp

def reFirst (o : Tri H ≃ Tri H) : (Tri H × I) × H ≃ ((Pair H × I) × H) × H where
  toFun z := ((((o z.1.1).2,z.1.2),z.2),(o z.1.1).1)
  invFun z := ((o.symm (z.2,z.1.1.1),z.1.1.2),z.1.2)
  left_inv z := by simp
  right_inv z := by simp

lemma extend (o : Tri H ≃ Tri H) (E : Tri H × I → Prop) (P : Tri H → Prop)
    (h : ∀ t y, E (t,y) → P t) :
    pr E ^ 4 ≤ pr (fun z : Tri H × Pair H × I =>
      E (z.1,z.2.2) ∧ corners (P ∘ o.symm) (o z.1) z.2.1) := by
  let Q := fun z : (Tri H × I) × H => E z.1 ∧ E (o.symm (partner (o z.1.1) z.2),z.1.2)
  have h1 : pr E ^ 2 ≤ pr Q := by
    simpa [Q, rePair, partner, add_comm] using resample E (rePair o)
  have h2 := resample Q (reFirst o)
  let g : ((Tri H × I) × H) × H ≃ Tri H × Pair H × I :=
    { toFun := fun z => (z.1.1.1,(z.2,z.1.2),z.1.1.2)
      invFun := fun z => (((z.1,z.2.2),z.2.1.2),z.2.1.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [show (4:ℕ) = 2*2 by decide, pow_mul, ← reparam g (fun z : Tri H × Pair H × I =>
      E (z.1,z.2.2) ∧ corners (P ∘ o.symm) (o z.1) z.2.1)]
  refine ((pow_le_pow_left₀ (by positivity) h1 2).trans h2).trans (pr_mono ?_)
  rintro ⟨⟨⟨t,y⟩,b⟩,a⟩ ⟨⟨he,hb⟩,ha,hc⟩
  refine ⟨he,?_,h _ _ hb,h _ _ ha,?_⟩
  · simpa [g] using h _ _ he
  · simpa [g,reFirst,fresh] using h _ _ hc

theorem simultaneous (P : Tri H → Prop) :
    pr P ^ 64 ≤ pr (allCorners P) := by
  have h1 := extend rot.symm (fun z : Tri H × Unit => P z.1) P (fun _ _ h => h)
  rw [pr_pad] at h1
  have h1' : pr P ^ 4 ≤ pr (fun z : Tri H × Pair H =>
      corners (P ∘ rot) (rot.symm z.1) z.2) := by
    rw [← pr_pad (fun z : Tri H × Pair H => corners (P ∘ rot) (rot.symm z.1) z.2) Unit,
      ← reparam (Equiv.prodAssoc (Tri H) (Pair H) Unit).symm]
    exact h1.trans (pr_mono fun _ h => h.2)
  have h2 := extend rot (fun z : Tri H × Pair H =>
      corners (P ∘ rot) (rot.symm z.1) z.2) P (fun _ _ h => h.1)
  have h3 := extend (Equiv.refl _) (fun z : Tri H × Pair H × Pair H =>
      corners (P ∘ rot) (rot.symm z.1) z.2.2 ∧
      corners (P ∘ rot.symm) (rot z.1) z.2.1) P (fun _ _ h => h.1.1)
  rw [show (64:ℕ) = 4 * 4 * 4 by decide, pow_mul, pow_mul]
  have h2' := (pow_le_pow_left₀ (by positivity) h1' 4).trans h2
  exact ((pow_le_pow_left₀ (by positivity) h2' 4).trans h3).trans
    (pr_mono fun _ h => ⟨h.2,h.1.2,h.1.1⟩)

#print axioms simultaneous
end Cyclic.Orders.Rect
end
