import OrdersWeylGridFlagCost
import OrdersFlagDefs

/-! One coordinate of promotion. The skew ignores the distinguished
step and is linear in every other step. The endpoints of a secant can
depend on the displacement, while all earlier tests remain available
at both endpoints. -/
noncomputable section
namespace Cyclic.Orders.Flag.Grid
open Finset Function
open Sharp (eps)
open NearFour NearFour.Exact
open scoped Classical BigOperators
set_option autoImplicit false

variable {p r m d n b : ℕ} {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
  {Z : ZMod p → Vec m} {T : Tensor r m} {s h : X p r} {S : Word r}
  {R W ζ : ℝ} {z : Fin r → Vec m} {j i : Fin r}

lemma skew_diff (T : Tensor r m) (hj : j ≠ i) (l x : Vec m) (z : Fin r → Vec m)
    {a c : Vec m} {k : ℕ} (he : c - a = (k:ℝ) • z j) :
    skew T i l x (update z j c) - skew T i l x (update z j a) =
      k * skew T i l x z := by
  have h (v : Vec m) :
      T (update (update z j c) i v) - T (update (update z j a) i v) =
        (k:ℝ) • T (update z i v) := by
    rw [update_comm hj,update_comm hj,← T.map_update_sub,he,T.map_update_smul]
    congr 2
    exact update_eq_self_iff.mpr (update_of_ne hj _ _).symm
  rw [skew,skew,skew,sub_sub_sub_comm,← LinearMap.sub_apply,← LinearMap.sub_apply,
    h,h,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_sub]

def Allowed (γ : Fin m → ZMod p) (χ : Fin d → ZMod p) (Z : ZMod p → Vec m)
    (s : X p r) (W : ℝ) (S : Word r) (h : X p r) (z : Fin r → Vec m) : Prop :=
  ∀ j, z j = edge Z (s j) (h j) ∨ (j ∈ S ∧ smallActive γ χ W (z j))

lemma Allowed.restore (hz : Allowed γ χ Z s W (insert j S) h z) (a : ZMod p) :
    Allowed γ χ Z s W S (update h j a) (update z j (edge Z (s j) a)) := by
  intro i
  by_cases hi : i = j
  · subst i
    simp only [update_self,true_or]
  · rw [update_of_ne hi,update_of_ne hi]
    exact (hz i).imp_right (fun hi' => ⟨(mem_insert.mp hi'.1).resolve_left hi,hi'.2⟩)

def Tests (γ : Fin m → ZMod p) (χ : Fin d → ZMod p) (Z : ZMod p → Vec m)
    (s : X p r) (T : Tensor r m) (n b : ℕ) (R W ζ : ℝ) (S : Word r) (h : X p r) : Prop :=
  ∀ i l x z, smallActive γ χ R l → smallActive γ χ W x → Allowed γ χ Z s W S h z →
    Cost (n+r+2) b S.card ζ (skew T i l x z)

theorem insert_axis [NeZero p] (hn : 2 ≤ n) (hz : Lifts n Z) (hs : StableGrid n Z)
    (hc : ∀ x, Congruent γ x (Z x)) (hζ : 0 ≤ ζ)
    (hW : W ≤ eps (2*(12*(n+r+2))+1)) (hj : j ∉ S)
    (ht : Tests γ χ Z s T n b R W ζ S h)
    (hp : eps (n+r+2) ≤ mass (Tests γ χ Z s T n b R W ζ S) j h) :
    Tests γ χ Z s T n b R W ζ (insert j S) h := by
  intro i l x z hl hx ha
  rw [card_insert_of_notMem hj]
  have endpoint (a : ZMod p) (ha' : Tests γ χ Z s T n b R W ζ S (update h j a)) :=
    ha' i l x _ hl hx (ha.restore a)
  have base := (endpoint (h j) (by rwa [update_eq_self])).next hζ
  by_cases hji : j = i
  · subst i
    simpa only [skew,update_idem] using base
  rcases ha j with same | ⟨_,small⟩
  · rwa [← same,update_eq_self] at base
  obtain ⟨a,ha',c,hc',k,hk,hk',he⟩ := secant (s:=s j) hn hz hs hc hp hW small
  exact (endpoint c hc').diff (endpoint a ha') hk hk' (skew_diff T hji l x z he)

#print axioms insert_axis
end Cyclic.Orders.Flag.Grid
end
