import OrdersDenomFlagDefs
import OrdersOrderedMass
import NetworkDilationAtoms

/-! The only carries needed are at the full vertex of each translated
cube. Add r! copies of the argument and one copy of each original
step. Their sum in the cyclic group is fixed, so the resulting sum
of lifts takes few values jointly. -/
noncomputable section
namespace Cyclic.Orders.Flag
open NearFour (Vec Regular defect)
open Finset Gowers
open Sharp (eps)
open Cube (pr values)
open Network.Dilation (joint_values value_factor)
open scoped Classical
set_option autoImplicit false

def phaseCost (r : ℕ) := 1 + (r.factorial+r)*(copiesDiag r*r)

lemma phaseCost_pos (r : ℕ) : 1 ≤ phaseCost r := Nat.le_add_right _ _

namespace Polar
variable {I H V Ω : Type} [AddCommGroup H] [AddCommGroup V] [Fintype H]
  {n p r m : ℕ}

def error (Z : H → V) (s : Finset I) (f : Ω → I → H) (x : Ω) :=
  (∑ i ∈ s, Z (f x i)) - Z (∑ i ∈ s, f x i)

lemma error_card [Fintype Ω] {Z : H → V} (hz : Regular n Z)
    (s : Finset I) (f : Ω → I → H) : (values (error Z s f)).card ≤ 2^(s.card*n) := by
  induction s using Finset.induction_on with
  | empty =>
    have h : values (error Z ∅ f) ⊆ {-Z 0} := by
      intro y hy
      obtain ⟨x,rfl⟩ := Network.Dilation.exists_value hy
      simp [error]
    simpa only [card_empty,zero_mul,pow_zero,card_singleton] using card_le_card h
  | @insert i s hi ih =>
    let g (x : Ω) := (f x i,∑ j ∈ s, f x j)
    have he : error Z (insert i s) f = fun x => error Z s f x + defect Z (g x) := by
      funext x
      simp only [error,defect,g,sum_insert hi]
      abel
    have hd : (values (fun x => defect Z (g x))).card ≤ 2^n := by
      refine (Network.Dilation.card_values _ (values (defect Z)) ?_).trans hz
      exact fun _ => Cube.value_mem _ _
    rw [he,card_insert_of_notMem hi,Nat.add_mul,one_mul,pow_add]
    exact (joint_values _ _ (· + ·)).trans (Nat.mul_le_mul ih hd)

lemma fixed_sum [Fintype I] [Fintype Ω] {Z : H → V} (hz : Regular n Z)
    (f : Ω → I → H) (u : H) (hu : ∀ x, ∑ i, f x i = u) :
    (values (fun x => ∑ i, Z (f x i))).card ≤ 2^(Fintype.card I*n) := by
  have he : (fun x => ∑ i, Z (f x i)) = fun x => error Z univ f x + Z u := by
    funext x
    rw [error,hu,sub_add_cancel]
  rw [he]
  refine (value_factor (error Z univ f) (· + Z u)).trans ?_
  simpa only [card_univ] using error_card hz univ f

def point (s a b c : ZMod p) (h : Fin r → ZMod p) : ZMod p :=
  s + (a + vertex (fun j => c*h j) b univ)

def offset (Z : ZMod p → Vec m) (s a b c : ZMod p) (h : Fin r → ZMod p) : Vec m :=
  r.factorial • Z (point s a b c h) + ∑ j, Z (h j)

variable [Fact (Nat.Prime p)] {Z : ZMod p → Vec m}

lemma slope (hp : r < p) : (r.factorial : ZMod p) * commonSlope r = -1 := by
  rw [commonSlope,mul_neg,mul_inv_cancel₀ (factorial_ne hp)]

lemma offset_card (hp : r < p) (hz : Regular n Z) (s a b : ZMod p) :
    (values (fun h : Fin r → ZMod p => offset Z s a b (commonSlope r) h)).card ≤
      2^((r.factorial+r)*n) := by
  let f := fun h : Fin r → ZMod p => Sum.elim
    (fun _ : Fin r.factorial => point s a b (commonSlope r) h) h
  have he (h : Fin r → ZMod p) : ∑ i, f h i = r.factorial • (s + (a+b)) := by
    simp only [f,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,Fintype.card_fin,
      point,vertex,← mul_sum,nsmul_eq_mul,mul_add,← mul_assoc,slope hp]
    simp only [neg_one_mul]
    abel
  have hc := fixed_sum hz f _ he
  simpa only [f,Fintype.sum_sum_type,Fintype.card_sum,Fintype.card_fin,Sum.elim_inl,Sum.elim_inr,
    sum_const,card_univ,offset] using hc

end Polar
end Cyclic.Orders.Flag
end
