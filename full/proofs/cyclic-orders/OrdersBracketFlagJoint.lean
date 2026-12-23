import OrdersBracketFlagPair

/-! Positivity and one-coordinate rescaling for the complex joint
cube mean. The translate family remains under its expectation. -/
noncomputable section
namespace Cyclic.Orders.Flag
open Finset Gowers
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {p r l m : ℕ}

namespace Diag

variable [NeZero p]

def box (f : ZMod p → ℂ) (h : Fin r → ZMod p) := 𝔼 x, cube (fun _ => f) h x

def cface (i : Fin r) (f : ZMod p → ℂ) (h : Fin r → ZMod p) (x : ZMod p) :=
  conj (face i (fun _ => f) h x)

lemma box_update (i : Fin r) (f : ZMod p → ℂ) (h : Fin r → ZMod p) (t : ZMod p) :
    box f (Function.update h i t) = autocorr (cface i f h) t := by
  rw [box,autocorr]
  refine expect_congr rfl fun x _ => ?_
  simp only [cube_split,cface,starRingEnd_apply,star_star]

omit [NeZero p] in
lemma cface_bdd (i : Fin r) {f : ZMod p → ℂ} (hf : Bdd f) (h : Fin r → ZMod p) :
    Bdd (cface i f h) := by
  intro x
  rw [cface,Complex.norm_conj,face,norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun w _ => (norm_twist _ _).le.trans (hf _))

omit [NeZero p] in
lemma cface_congr (i : Fin r) (f : ZMod p → ℂ) {h h' : Fin r → ZMod p}
    (hh : ∀ j, j ≠ i → h j = h' j) : cface i f h = cface i f h' := by
  funext x
  apply congrArg (starRingEnd ℂ)
  refine prod_congr rfl fun w hw => ?_
  have he : (∑ j ∈ w, h j) = ∑ j ∈ w, h' j :=
    sum_congr rfl fun j hj => hh j (by rintro rfl; exact notMem_of_erase_pow hw hj)
  rw [vertex,he,vertex]

lemma twist_prod {ι : Type} (s : Finset ι) (n : ℕ) (u : ι → ℂ) :
    twist n (∏ i ∈ s, u i) = ∏ i ∈ s, twist n (u i) := by
  by_cases hn : n%2 = 0 <;> simp [twist,hn]

omit [NeZero p] in
lemma cface_translates (i : Fin r) (f : ZMod p → ℂ) (h : Fin r → ZMod p)
    (v : Fin l → ZMod p) :
    cface i (translates f v) h = translates (cface i f h) v := by
  funext x
  simp only [cface,face,translates,twist_prod,map_prod]
  rw [prod_comm]
  exact prod_congr rfl fun j _ => prod_congr rfl fun w _ =>
    by rw [vertex,vertex,add_right_comm]

def joint (c : Fin r → ZMod p) (f g : ZMod p → ℂ) :=
  (𝔼 h, box f h * box g (fun j => c j * h j)).re

def sectionPair (i : Fin r) (c : Fin r → ZMod p) (f g : ZMod p → ℂ) (h : Fin r → ZMod p) :=
  pair (cface i f h) (cface i g (fun j => c j * h j)) (c i)

lemma sections (i : Fin r) (c : Fin r → ZMod p) (f g : ZMod p → ℂ) :
    (𝔼 h, box f h * box g (fun j => c j * h j)) =
      (↑(𝔼 h, sectionPair i c f g h) : ℂ) := by
  have he (h : Fin r → ZMod p) (t : ZMod p) :
      (fun j => c j * Function.update h i t j) =
        Function.update (fun j => c j * h j) i (c i*t) := by
    funext j
    by_cases hj : j=i <;> simp [hj]
  rw [← expect_update i,Complex.ofReal_expect]
  simp only [he,box_update,pair_eq,sectionPair]

lemma joint_sections (i : Fin r) (c : Fin r → ZMod p) (f g : ZMod p → ℂ) :
    joint c f g = 𝔼 h, sectionPair i c f g h := by
  rw [joint,sections i,Complex.ofReal_re]

lemma section_nn (i : Fin r) (c : Fin r → ZMod p) (f g : ZMod p → ℂ)
    (h : Fin r → ZMod p) : 0 ≤ sectionPair i c f g h :=
  pair_nn _ _ _

lemma joint_nn (hr : 0 < r) (c : Fin r → ZMod p) (f g : ZMod p → ℂ) :
    0 ≤ joint c f g := by
  rw [joint_sections ⟨0,hr⟩]
  exact expect_nonneg fun _ _ => section_nn _ _ _ _ _

lemma joint_norm (hr : 0 < r) (c : Fin r → ZMod p) (f g : ZMod p → ℂ) :
    ‖𝔼 h, box f h * box g (fun j => c j * h j)‖ = joint c f g := by
  let i : Fin r := ⟨0,hr⟩
  rw [sections i,← joint_sections,Complex.norm_real,Real.norm_of_nonneg (joint_nn hr _ _ _)]

lemma section_shift [Fact (Nat.Prime p)] (i : Fin r) (c : Fin r → ZMod p)
    {f : ZMod p → ℂ} (hf : Bdd f) (g : ZMod p → ℂ) (hc : c i ≠ 0)
    (hl : 0 < l) {k : ZMod p} (hk : k*l = c i) (h : Fin r → ZMod p) :
    sectionPair i c f g h ^ l ≤
      𝔼 v : Fin l → ZMod p, sectionPair i (Function.update c i k) f (translates g v) h := by
  let y := fun j => c j * h j
  have he : cface i g (fun j => Function.update c i k j * h j) = cface i g y :=
    cface_congr _ _ fun j hj => by simp [hj,y]
  simp only [sectionPair,Function.update_self,cface_translates,he]
  exact pair_shift (cface_bdd i hf h) (cface i g y) hc hl hk

theorem joint_shift [Fact (Nat.Prime p)] (i : Fin r) (c : Fin r → ZMod p)
    {f : ZMod p → ℂ} (hf : Bdd f) (g : ZMod p → ℂ) (hc : c i ≠ 0)
    (hl : 0 < l) {k : ZMod p} (hk : k*l = c i) :
    joint c f g ^ l ≤
      𝔼 v : Fin l → ZMod p, joint (Function.update c i k) f (translates g v) := by
  simp only [joint_sections i]
  apply le_trans (expect_power _ (section_nn i c f g) hl)
  rw [expect_comm]
  exact expect_le_expect fun h _ => section_shift i c hf g hc hl hk h

#print axioms joint_norm
#print axioms joint_shift
end Diag
end Cyclic.Orders.Flag
end
