import OrdersUnitsTransModel
import OrdersUnitsTransReduce

/-! The polynomial upstairs has module component lQ. Its change
over each fibre is an integral translation-module element after
transport back to the identity. This yields exact descent, even though
neither of the chosen pointwise representatives need be continuous. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Trans
open Nil Nil.Bin
open Nil.Quant (Coeff Whole act)
open scoped Classical
set_option autoImplicit false
variable {d D : ℕ} {G : Model d} (h : G.step < D)

def pair (x : Vec d) (a : Coeff G) : Vec (dim G) := (raw h).decode (pack G D x a)

@[simp] lemma pair_encode (x : Vec d) (a : Coeff G) :
    (raw h).encode (pair h x a) = pack G D x a := (raw h).encode_decode _

lemma pair_lattice {x : Vec d} {a : Coeff G} :
    integral (pair h x a) ↔ integral x ∧ Whole G a := by
  rw [pair,Raw.decode_integral_iff]
  constructor
  · intro ha
    exact ⟨by simpa only [base_pack] using base_integral G D ha,
      by simpa only [coeff_pack] using coeff_whole G D ha⟩
  exact fun ha => pack_integral G D ha.1 ha.2

lemma pair_mul (x y : Vec d) (a b : Coeff G) :
    (group h).mul (pair h x a) (pair h y b) =
      pair h (G.mul x y) (a + act G x b) := by
  rw [pair,pair,← Raw.decode_mul]
  change (raw h).decode (op G D _ _) = _
  simp only [op,base_pack,coeff_pack,pair]

lemma pair_inv (x : Vec d) (a : Coeff G) :
    (group h).inv (pair h x a) = pair h (G.inv x) (act G (G.inv x) (0-a)) := by
  apply Model.inv_unique
  rw [pair_mul,← Quant.act_mul,G.mul_inv,Quant.act_zero_base,add_sub_cancel]
  rw [pair,show pack G D 0 0 = 0 from pack_read G D 0,Raw.decode_zero]

lemma pair_equiv (x y : Vec d) (a b : Coeff G) :
    (group h).EquivMod (pair h x a) (pair h y b) ↔
      G.EquivMod x y ∧ Whole G (act G (G.inv x) (b-a)) := by
  rw [Model.EquivMod,pair_inv,pair_mul,← Quant.act_add,show 0-a+b = b-a by abel,pair_lattice]
  rfl

lemma pair_vertical (Q : Index G) {x y : Vec d} (hxy : G.EquivMod x y) {s t : ℝ}
    (hp : ∀ z, integral z → ∃ j : ℤ, (t-s) * mon Q.val (G.mul z (G.inv x)) = j) :
    (group h).EquivMod (pair h x (term Q s)) (pair h y (term Q t)) :=
  (pair_equiv h _ _ _ _).mpr ⟨hxy,change_whole Q hp⟩

lemma pair_adjust (x : Vec d) (a : Coeff G) {w : Coeff G} (hw : Whole G w) :
    (group h).EquivMod (pair h x a) (pair h x (a + act G x w)) := by
  apply (pair_equiv h _ _ _ _).mpr
  rw [add_sub_cancel_left,← Quant.act_mul,G.inv_mul,Quant.act_zero_base]
  exact ⟨.refl _,hw⟩

lemma pair_cube (Q : Index G) (hq : grade G Q = G.step)
    {j : ℕ} {x : Vertex j → Vec d} {l : Vertex j → ℝ}
    (hx : G.Cube x) (hl : BoolPoly (D-G.step) l) :
    (group h).Cube (fun u => pair h (x u) (term Q (l u))) := by
  apply (raw h).decode_cube (c := fun u => pack G D (x u) (term Q (l u)))
  change ∀ i, BoolPoly (weight G D i) (fun u => pack G D (x u) (term Q (l u)) i)
  refine keys G D ?_
  rintro (i|a)
  · simp only [weight_key,wt,pack_left]
    exact hx.boolPoly i
  simp only [weight_key,wt,pack_right,term]
  by_cases ha : a = Q
  · simpa only [ha,hq,if_true]
  simp only [if_neg ha]
  exact Coord.BoolPoly.const _

variable {H₀ H : Type} [AddCommGroup H₀] [AddCommGroup H]

lemma descent {π : H₀ →+ H} (hs : Function.Surjective π)
    {g : H₀ → Vec d} {l : H₀ → ℝ} {Q : Index G} (hq : grade G Q = G.step)
    (hg : ∀ (j : ℕ) x (a : Fin j → H₀), G.Cube (fun u => g (affine x a u)))
    (hl : ∀ (j : ℕ) x (a : Fin j → H₀), BoolPoly (D-G.step) (fun u => l (affine x a u)))
    {p : H → Vec (dim G)}
    (he : ∀ x, (group h).EquivMod (pair h (g x) (term Q (l x))) (p (π x))) :
    (group h).Polynomial p := by
  intro j x a
  obtain ⟨y,rfl⟩ := hs x
  choose b hb using fun i => hs (a i)
  refine ⟨_,pair_cube h Q hq (hg j y b) (hl j y b),fun u => ?_⟩
  simpa only [affine,map_add,map_sum,hb] using he (affine y b u)

theorem representatives {B : ℝ} (hB : 1 ≤ B) (Q : Index G) (hq : grade G Q = G.step)
    (π : H₀ →+ H) (hs : Function.Surjective π) (r : H → Vec d) (v : H → ℝ)
    (hr : ∀ x, ‖r x‖ ≤ B) (hv : ∀ x, |v x| ≤ B)
    (g : H₀ → Vec d) (l : H₀ → ℝ)
    (hg : ∀ (j : ℕ) x (a : Fin j → H₀), G.Cube (fun u => g (affine x a u)))
    (hl : ∀ (j : ℕ) x (a : Fin j → H₀), BoolPoly (D-G.step) (fun u => l (affine x a u)))
    (he : ∀ x, G.EquivMod (g x) (r (π x))) (hi : ∀ x, ∃ z : ℤ, l x - v (π x) = z)
    (hp : ∀ x y, π x = π y → ∀ z, integral z → ∃ j : ℤ,
      (l y - l x) * mon Q.val (G.mul z (G.inv (g x))) = j) :
    ∃ T : H → Coeff G, (group h).Polynomial (fun x => pair h (r x) (T x)) ∧
      (∀ x, ‖pack G D (r x) (T x)‖ ≤ B) ∧
      ∀ x i, grade G i = G.step → T x i = term Q (v x) i := by
  choose σ hσ using hs
  have hi' (x : H) : ∃ z : ℤ, l (σ x) - v x = z := by simpa only [hσ] using hi (σ x)
  choose w hw hb ht using fun x => prescribe Q (r x) (hi' x) hB (hv x)
  refine ⟨fun x => term Q (l (σ x)) + act G (r x) (w x),?_,
    fun x => pack_norm G D (hr x) (hb x),ht⟩
  apply descent h (π := π) (fun x => ⟨σ x,hσ x⟩) hq hg hl
  intro x
  have hσ' : π x = π (σ (π x)) := (hσ _).symm
  have hr' : G.EquivMod (g x) (g (σ (π x))) :=
    (he x).trans (by simpa only [hσ] using (he (σ (π x))).symm)
  have he' : G.EquivMod (g (σ (π x))) (r (π x)) := by simpa only [hσ] using he (σ (π x))
  refine (pair_vertical h Q hr' (hp _ _ hσ')).trans (Model.EquivMod.trans ?_
    (pair_adjust h _ _ (hw (π x))))
  apply (pair_equiv h _ _ _ _).mpr
  rw [sub_self,Quant.act_zero]
  exact ⟨he',fun _ => ⟨0,by simp⟩⟩

#print axioms pair_equiv
#print axioms pair_vertical
#print axioms representatives
end Cyclic.Orders.Agreement.Trans
end
