import NetworkCompareDefs

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Network
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {n d k : ℕ}

open scoped Pointwise
open Cube (len values defects pr)
namespace Compare
variable {A : Finset V} {K : ℝ} {S : H → Prop} {E : H × H × H → Prop}
variable {B : H → H → V} {F : Finset (H → V)}

abbrev Fibre (E : Triple H → Prop) (s : H) := {t // E t ∧ total t = s}

lemma num_by {Y Z : Type} [Fintype Y] [Fintype Z] (P : Y → Prop) (f : Y → Z) :
    num P = ∑ z, num (fun y => P y ∧ f y = z) := by
  simp only [num_sum]
  rw [sum_comm (s := (univ : Finset Z))]
  apply sum_congr rfl
  intro y _
  by_cases h : P y <;> simp [h]

lemma fibre_energy (E : Triple H → Prop) :
    (num E)^2 ≤ size H * ∑ s, (size (Fibre E s))^2 := by
  have hc : num E = ∑ s, size (Fibre E s) := by
    rw [num_by E total]
    apply sum_congr rfl
    intro s _
    unfold size num Fibre
    rw [Fintype.card_subtype]
    congr 3
  rw [hc]
  simpa only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,size] using
    sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun s => size (Fibre E s))

variable (G : Triple H → Triple H → Prop)

def coupled (E : Triple H → Prop) (u : H × H) (t : Triple H) :=
  E t ∧ E (shift u t) ∧ G t (shift u t)

def distance (t t' : Triple H) := (t'.1-t.1,t'.2.1-t.2.1)

omit [Fintype H] in
lemma shift_distance {t t' : Triple H} (h : total t = total t') :
    shift (distance t t') t = t' := by
  rcases t with ⟨a,b,c⟩
  rcases t' with ⟨x,y,z⟩
  simp only [total] at h
  simp only [shift,distance,add_sub_cancel]
  have e : a+b+c-(x+y) = z := by rw [h,add_sub_cancel_left]
  simp only [Prod.mk.injEq,true_and]
  exact (show c + -(x-a+(y-b)) = a+b+c-(x+y) by abel).trans e

lemma fibre_count (E : Triple H → Prop) (s : H) :
    num (fun p : Fibre E s × Fibre E s => G p.1 p.2) ≤
      num (fun p : (H×H) × Triple H => coupled G E p.1 p.2 ∧ total p.2 = s) := by
  apply num_inj (fun p => (distance p.1 p.2,p.1.val))
  · rintro ⟨a,b⟩ h
    change G a b at h
    change coupled G E (distance a.val b.val) a.val ∧ total a.val = s
    unfold coupled
    rw [shift_distance (a.property.2.trans b.property.2.symm)]
    exact ⟨⟨a.property.1,b.property.1,h⟩,a.property.2⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩ _ _ e
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
    have ha : a = c := Subtype.ext h₂
    subst c
    have hb := congrArg (fun u => shift u a.val) h₁
    dsimp only at hb
    rw [shift_distance (a.property.2.trans b.property.2.symm),
      shift_distance (a.property.2.trans d.property.2.symm)] at hb
    exact Prod.ext rfl (Subtype.ext hb)

def Frequent (E : Triple H → Prop) :=
  ∀ s, (1/2) * size (Fibre E s)^2 ≤ num (fun p : Fibre E s × Fibre E s => G p.1 p.2)

lemma shift_count (h : Frequent G E) :
    (num E)^2 ≤ 2 * size H * ∑ u, num (coupled G E u) := by
  let P := fun p : (H×H) × Triple H => coupled G E p.1 p.2
  have hc : num P = ∑ u, num (coupled G E u) := num_pairs (coupled G E)
  have h₁ : (1/2) * (∑ s, size (Fibre E s)^2) ≤ num P := by
    rw [num_by P (fun p => total p.2),mul_sum]
    exact sum_le_sum (fun s _ => (h s).trans (fibre_count G E s))
  rw [hc] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ (size_nonneg H)
  linarith [fibre_energy E]

lemma triple_size (H : Type) [Fintype H] : size (Triple H) = size H ^ 3 := by
  unfold Triple
  rw [size_prod,size_prod]
  ring

/-- Fix the two independent shifts. The final shift is forced by the total. -/
theorem choose_shift (hk : 2 ≤ K) (hE : 1/K^7 ≤ pr E) (h : Frequent G E) :
    ∃ u, 1/K^15 ≤ pr (coupled G E u) := by
  have hK : 0 < K := by linarith
  have hN := size_pos H
  rw [Cube.le_pr,triple_size] at hE
  have h₁ := (pow_le_pow_left₀ (by positivity) hE 2).trans (shift_count G h)
  have h₂ : size (H × H) * (1/K^15 * size (Triple H)) ≤ ∑ u, num (coupled G E u) := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * size H by positivity)
    apply le_trans _ h₁
    rw [size_prod,triple_size]
    field_simp
    exact hk
  obtain ⟨u,hu⟩ := good_point _ _ h₂
  exact ⟨u,(Cube.le_pr _ _).mpr hu⟩

#print axioms choose_shift

end Compare
end Cyclic.Network
end
