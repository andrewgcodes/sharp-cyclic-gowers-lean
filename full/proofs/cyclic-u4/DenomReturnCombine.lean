import DenomReturnTags
import DenomReturnDelta
import DenomReturnApprox

/-! Freeze the palette on new internal cubes and remove the remaining
tag. All density losses stay linear in the input bit parameter l. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Denom.Return
open Counting Cube Exact Partners
open Partners.Strip (H J ρ Z)
set_option autoImplicit false

variable {p j n m l d e k a b c : ℕ}


def secondLoss (l : ℕ) := firstLoss l*8+5*l+2000000*(5*l)
def varBits (l m : ℕ) := (linBits (5*l)+1)+deltaBits (modelCost l m)

variable [NeZero p]

theorem ann_box (p j : ℕ) (u : Box (J p j)) : p^2 • u = 0 := by
  obtain ⟨x,a,b,c⟩ := u
  simp only [Prod.smul_mk,Strip.annihilate (p^2) j,Prod.mk_zero_zero]

theorem freeze_again (hl : 2 ≤ l) (hp : Nat.Prime p) (ht : 2^((5*l)^50) < p)
    {B : J p j → Prop} {g : J p j → ℝ}
    (hb : 1/2^(firstLoss l) ≤ pr B) (h : Frame (5*l) (delta g)) :
    ∃ (E : Box (J p j) → Prop) (w : Box (J p j) → ℝ),
      Vary (linBits (5*l)+1) w ∧ 1/2^(secondLoss l) ≤ pr E ∧
      ∀ u, E u → internal B u ∧ delta g u = w u := by
  have hi := internal_mass (by norm_num : (2:ℝ) ≤ 2) ((popular B _).mp hb)
  obtain ⟨p₀,hp₀,hh⟩ := h.freeze hi
  obtain ⟨d,hd,z,L,t,hz,ht',he⟩ :=
    lift_data (by omega : 2 ≤ 5*l) hp ht (ann_box p j) hp₀
  let E := fun (v : ℝ) u => (internal B u ∧ p₀ u = delta g u) ∧ t u = v
  obtain ⟨v,_,hv⟩ := frequent E (by norm_num : (2:ℝ) ≤ 2)
    (show len (values t) ≤ 2^(2000000*(5*l)) from ht') hh
    (fun u hu => ⟨_,value_mem _ _,hu,rfl⟩)
  have hw : Vary (linBits (5*l)) (fun u => L (z u)) :=
    (Vary.linear L hz).mono (Nat.add_le_add_right hd _)
  refine ⟨E v,_,hw.add (Vary.const v),hv,?_⟩
  rintro u ⟨⟨hu,hu'⟩,ht⟩
  exact ⟨hu,hu'.symm.trans (by rw [he,ht])⟩

theorem varying_error (hl : 2 ≤ l) (hp : Nat.Prime p) (ht : 2^((5*l)^50) < p)
    {B : J p j → Prop} {g M q : J p j → ℝ}
    (hb : 1/2^(firstLoss l) ≤ pr B) (h : Frame (5*l) (delta g))
    (hM : Expansion (modelCost l m) M) (hg : ∀ x, B x → g x = M x + q x) :
    ∃ (E : Box (J p j) → Prop) (w : Box (J p j) → ℝ),
      Vary (varBits l m) w ∧ 1/2^(secondLoss l) ≤ pr E ∧
      ∀ u, E u → internal B u ∧ delta q u = w u := by
  obtain ⟨E,w,hw,he,hh⟩ := freeze_again hl hp ht hb h
  refine ⟨E,_,hw.sub hM.variable,he,?_⟩
  intro u hu
  obtain ⟨hi,hδ⟩ := hh u hu
  have hs : (fun i => q (vertex i u)) = fun i => (g-M) (vertex i u) := by
    funext i
    rw [Pi.sub_apply,hg _ (hi i)]
    abel
  exact ⟨hi,(congrArg alt hs).trans ((delta_sub g M u).trans (by rw [hδ]))⟩

def tagBudget (l m : ℕ) := tagSize (secondLoss l) (varBits l m) (tagCost l m)
def required (l m : ℕ) := max (2^(gapCost l^50)) (max (2^((5*l)^50))
  (2^(tagRow (secondLoss l) (varBits l m) (tagCost l m))))

def outBits (C l m : ℕ) := modelCost l m + (tagBudget l m ^ C + tagBudget l m ^ C)
def outLoss (C l : ℕ) := (secondLoss l+1)*C

theorem package_tag {A : H p j → Prop} {f : H p j → ℝ} {B : J p j → Prop}
    {M q : J p j → ℝ} (hM : Expansion m M)
    (hf : ∀ x, B x → A (ρ p j x) ∧ f (ρ p j x) = M x + q x)
    (hq : Result B q 2 l n n) :
    Output l (m+(n+n)) A f := by
  obtain ⟨d,hd,P,S,hs,hw⟩ := hq
  have h : ∀ x ∈ S, ∃ z : Fin d → ℤ, (∀ i, (z i).natAbs ≤ 2^n) ∧ q x = ev P z :=
    fun x hx => (hw x hx).2
  choose! c hc he using h
  let z := fun x => if x ∈ S then c x else 0
  have hz (x i) : (z x i).natAbs ≤ 2^n := by
    unfold z
    split
    next h => exact hc x h i
    next => simp
  have hZ := (Expansion.integer P z hz).mono (Nat.add_le_add_right hd _)
  refine ⟨_,hM.add hZ,hs.trans ?_⟩
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨ha,hf'⟩ := hf x (hw x hx).1
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨ha,by rw [hf',he x hx,show z x = c x by simp [z,hx]]⟩

theorem return_description {C : ℕ} (hbox : BoxTheorem C)
    (hl : 2 ≤ l) (hp : Nat.Prime p) (ht : required l m < p)
    {A : H p j → Prop} {f : H p j → ℝ} (h : Strip.Description l m A f) :
    Output (outLoss C l) (outBits C l m) A f := by
  rw [required,max_lt_iff,max_lt_iff] at ht
  obtain ⟨B,M,q,hM,hq,hb,hf,g,hg,he⟩ := approximate hl hp ht.1 h
  obtain ⟨E,w,hw,hE,hh⟩ := varying_error hl hp ht.2.1 hb hg hM he
  have hu := kill_tag hbox B q E w hw hE (show len (values q) ≤ 2^(tagCost l m) from hq)
    hh hp ht.2.2 (ann_box p j)
  exact package_tag hM hf hu

#print axioms freeze_again
#print axioms varying_error
#print axioms return_description
end Cyclic.Denom.Return
end
