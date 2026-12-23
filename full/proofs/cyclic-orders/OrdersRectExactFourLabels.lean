import OrdersRectExactFourForms
import OrdersReturnExactFourDefs
import OrdersOrderedMass

/-! Expose the true horizontal label, a constant coordinate and the
unchanged visible lift tuple. Its doubling is controlled at the small
scale, even when the test family is arbitrarily large. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Axis
open Finset
open Sharp (eps)
open Cube (pr)
open scoped Classical Pointwise
set_option autoImplicit false
variable {p r s n m L t A : ℕ} {I : Type}

abbrev Label (p r : ℕ) := ZMod p × ℝ × Vec r

def label (Z : ZMod p → Vec r) (a : ZMod p) : Label p r := (a,1,Z a)

lemma label_inj (Z : ZMod p → Vec r) : Function.Injective (label Z) :=
  fun _ _ h => congrArg Prod.fst h

def coeff (Q : BiAffine r s) (z : Vec r) (j : Fin s) :=
  Q.right (Pi.single j 1) + Q.bil z (Pi.single j 1)

def act (Q : I → BiAffine r s) (χ : Fin s → ZMod p) : Label p r →+ (I → Slope χ) :=
  AddMonoidHom.mk' (fun y i => slopeMk χ (fun j =>
    y.2.1 * (Q i).right (Pi.single j 1) + (Q i).bil y.2.2 (Pi.single j 1))) (by
      intro x y
      funext i
      rw [Pi.add_apply,← map_add]
      apply congrArg (slopeMk χ)
      funext j
      simp only [Prod.snd_add,Prod.fst_add,add_mul,map_add,LinearMap.add_apply,Pi.add_apply]
      ring)

lemma act_label (Q : I → BiAffine r s) (χ : Fin s → ZMod p)
    (Z : ZMod p → Vec r) (a : ZMod p) :
    act Q χ (label Z a) = fun i => slopeMk χ (coeff (Q i) (Z a)) := by
  funext i
  change slopeMk χ (fun j => 1 * (Q i).right (Pi.single j 1) +
    (Q i).bil (Z a) (Pi.single j 1)) = _
  simp only [one_mul]
  rfl

lemma coord_sum (U : Vec s →ₗ[ℝ] ℝ) (y : Vec s) :
    ∑ j, U (Pi.single j 1)*y j = U y := by
  have h : ∑ j, y j • U (Pi.single j 1) = U y := by
    have hh : ∑ j, y j • (Pi.single j 1 : Vec s) = y := by
      simp only [←Pi.single_smul',smul_eq_mul,mul_one,univ_sum_single]
    simpa only [map_sum,map_smul] using congrArg U hh
  simpa only [smul_eq_mul,mul_comm] using h

lemma formula (Q : BiAffine r s) (z : Vec r) (y : Vec s) :
    Q.eval z y = Q.const + Q.left z + ∑ j, coeff Q z j * y j := by
  simp only [BiAffine.eval,coeff,add_mul,sum_add_distrib,coord_sum,add_assoc]

variable [NeZero p]

def domain (A : ZMod p → Prop) (Z : ZMod p → Vec r) :=
  (univ.filter A).image (label Z)

lemma domain_mem {A : ZMod p → Prop} (Z : ZMod p → Vec r) {a : ZMod p} (ha : A a) :
    label Z a ∈ domain A Z := mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩

lemma domain_card (A : ZMod p → Prop) (Z : ZMod p → Vec r) :
    (domain A Z).card = (univ.filter A).card :=
  card_image_of_injective _ (label_inj _)

lemma mass_iff {A : ZMod p → Prop} :
    eps n ≤ pr A ↔ p ≤ 2^n*(univ.filter A).card := by
  rw [eps,Cube.le_pr,one_div,inv_mul_le_iff₀ (by positivity),Counting.size,ZMod.card,Counting.num]
  norm_cast

lemma domain_inv {A : ZMod p → Prop} {Z : ZMod p → Vec r} {b : Label p r}
    (hb : b ∈ domain A Z) : ∃ x, label Z x = b := by
  obtain ⟨x,_,hx⟩ := mem_image.mp hb
  exact ⟨x,hx⟩

lemma graph_small [DecidableEq (Label p r)] {Z : ZMod p → Vec r} (hZ : Lifts m Z)
    {A : ZMod p → Prop} (ha : eps n ≤ pr A) :
    (domain A Z - domain A Z).card ≤ 2^(n+m)*(domain A Z).card := by
  let f := fun y : ZMod p × Vec r => ((y.1,0,Z y.1 - y.2) : Label p r)
  have hs : domain A Z - domain A Z ⊆
      (univ ×ˢ Cube.values (defect Z)).image f := by
    intro y hy
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hy
    obtain ⟨x,rfl⟩ := domain_inv ha
    obtain ⟨z,rfl⟩ := domain_inv hb
    refine mem_image.mpr ⟨(x-z,defect Z (x-z,z)),mem_product.mpr
      ⟨mem_univ _,Cube.value_mem _ _⟩,?_⟩
    simp only [f,defect,sub_add_cancel,label,Prod.mk_sub_mk,sub_self,Prod.mk.injEq,true_and]
    abel
  apply (card_le_card hs).trans
  apply card_image_le.trans
  rw [card_product,card_univ,ZMod.card,domain_card,pow_add]
  exact (Nat.mul_le_mul (mass_iff.mp ha) hZ.regular).trans_eq (by ring)

lemma retain {S : ZMod p → Prop} {Z : ZMod p → Vec r} {U : Finset (Label p r)}
    (hs : eps n ≤ pr S) (hu : U ⊆ domain S Z)
    (hc : (domain S Z).card ≤ 2^m*U.card) :
    (∀ a, label Z a ∈ U → S a) ∧ eps (n+m) ≤ pr (fun a => label Z a ∈ U) := by
  constructor
  · intro a h
    obtain ⟨b,hb,he⟩ := mem_image.mp (hu h)
    exact label_inj _ he ▸ (mem_filter.mp hb).2
  have he : U ⊆ domain (fun a => label Z a ∈ U) Z := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp (hu hx)
    exact domain_mem (A := fun a => label Z a ∈ U) Z hx
  have hm := hc.trans (Nat.mul_le_mul_left _ (card_le_card he))
  rw [domain_card,domain_card] at hm
  rw [mass_iff,pow_add,mul_assoc]
  exact (mass_iff.mp hs).trans (Nat.mul_le_mul_left _ hm)

#print axioms graph_small
#print axioms retain
end Cyclic.Orders.NearFour.Exact.Axis
end
