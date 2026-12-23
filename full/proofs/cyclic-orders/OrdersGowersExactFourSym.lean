import OrdersGowersExactFourInterfaces
import OrdersGowersExactFourTone

/-! The two diagonal directions have slopes -1 and -1/2. Their
product is already the factor 1/2 needed for symmetrization. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Test
open Finset Gowers
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m : ℕ} {Z : ZMod p → Vec m} {T : Tri m} {V : Index p → Form m}

def atPair (T : Tri m) (a b : Vec m) : Form m := (T.flip a).flip b

def averaged (T : Tri m) : Tri m where
  toFun l := (2:ℝ)⁻¹ • (T l + (T l).flip)
  map_add' a b := by
    apply LinearMap.ext₂
    intro x y
    simp only [map_add,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.flip_apply,smul_eq_mul]
    ring
  map_smul' a b := by
    apply LinearMap.ext₂
    intro x y
    simp only [map_smul,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.flip_apply,
      smul_eq_mul,RingHom.id_apply]
    ring

lemma averaged_apply (T : Tri m) (l x y : Vec m) :
    averaged T l x y = (T l x y + T l y x)/2 := by
  change (2:ℝ)⁻¹ * _ = _
  rw [div_eq_inv_mul]
  rfl

lemma averaged_symm (T : Tri m) (l x y : Vec m) :
    averaged T l x y = averaged T l y x := by rw [averaged_apply,averaged_apply,add_comm]

lemma Leading.proper_eq (h : Leading Z T V) (s a : Index p) (l : Vec m) :
    proper V s a l = T l (edge Z s.1 a.1) (edge Z s.2 a.2) := by
  obtain ⟨F,G,h⟩ := h
  simp only [proper,diff,edge,LinearMap.add_apply,LinearMap.sub_apply,h,
    Prod.fst_add,Prod.snd_add,add_zero,map_sub]
  ring

def replace [Fact (Nat.Prime p)] (Z : ZMod p → Vec m) (T : Tri m) (V : Index p → Form m)
    (s A : Index p) (b c : Vec m) : Form m :=
  V s - V (s + (-A.1,-A.1)) - V (s + (-(A.2/2),-(A.2/2))) +
    atPair T (b - Z A.1 - (2:ℝ)⁻¹ • Z A.2) (c - Z A.1 - (2:ℝ)⁻¹ • Z A.2)

theorem replaced [Fact (Nat.Prime p)] (Z : ZMod p → Vec m) (T : Tri m)
    (V : Index p → Form m) (s : Index p) (b c : Vec m) :
    Leading Z (averaged T) (fun h => replace Z T V s h b c) := by
  refine ⟨fun x l => V s l - V (s + (-x,-x)) l + T l (b-Z x) (c-Z x),
    fun y l => - V (s + (-(y/2),-(y/2))) l +
      T l (b - (2:ℝ)⁻¹ • Z y) (c - (2:ℝ)⁻¹ • Z y) - T l b c,?_⟩
  intro h l
  simp only [replace,atPair,averaged_apply,LinearMap.sub_apply,LinearMap.add_apply,
    LinearMap.flip_apply,map_sub,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

#print axioms averaged_symm
#print axioms Leading.proper_eq
#print axioms replaced
end Cyclic.Orders.NearFour.Exact.Test
end
