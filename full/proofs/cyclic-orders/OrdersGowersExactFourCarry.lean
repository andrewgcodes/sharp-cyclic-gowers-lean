import OrdersGowersExactFourSym
import OrdersGowersExactFourAmplify
import OrdersReturnNearFourStack

/-! The last diagonal vertex is the only mixed term. Four defects
suffice to freeze its two arguments simultaneously. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Test
open Finset Gowers
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m n j : ℕ} [Fact (Nat.Prime p)] {Z : ZMod p → Vec m}

def last (b : ZMod p) (h : Index p) := b + -h.1 + -(h.2/2)
def pair (a b : ZMod p) (h : Index p) : Index p :=
  (a+last b h,h.1+h.2/2)
def cross (h : Index p) : Index p := (h.1,h.2/2)
def halfPair (h : Index p) : Index p := (h.2/2,h.2/2)

def offset (Z : ZMod p → Vec m) (a b : ZMod p) (h : Index p) : Vec m :=
  edge Z a b + defect Z (pair a b h) + defect Z (cross h) -
    (2:ℝ)⁻¹ • defect Z (halfPair h)

lemma last_edge (hp : 2 < p) (Z : ZMod p → Vec m) (a b : ZMod p) (h : Index p) :
    edge Z a (last b h) = offset Z a b h - Z h.1 - (2:ℝ)⁻¹ • Z h.2 := by
  have hz : (2:ZMod p) ≠ 0 := by
    have h := (ZMod.natCast_eq_zero_iff (2:ℕ) p).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) hp)
    simpa using h
  have h₂ : h.2/2 + h.2/2 = h.2 := by rw [← two_mul,mul_div_cancel₀ _ hz]
  have he : a+last b h+(h.1+h.2/2) = a+b := by unfold last; abel
  funext i
  simp only [offset,edge,defect,pair,cross,halfPair,he,h₂,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul]
  ring

def arguments (s t : Index p) (h : Index p) : Fin 4 → Index p :=
  ![pair s.1 t.1 h,pair s.2 t.2 h,cross h,halfPair h]

lemma freeze (hz : Regular n Z) (s t : Index p) {E : Index p → Prop} (he : eps j ≤ Cube.pr E) :
    ∃ b c : Vec m, ∃ S : Index p → Prop, eps (j+n*4) ≤ Cube.pr S ∧
      ∀ h, S h → E h ∧ offset Z s.1 t.1 h = b ∧ offset Z s.2 t.2 h = c := by
  obtain ⟨i,hi⟩ := PairProof.encode (defect Z) hz
  let e : (Fin 4 → Fin (2^n)) ≃ Fin (2^(n*4)) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,pow_mul])
  let tag := fun h => e (i ∘ arguments s t h)
  obtain ⟨v,hv⟩ := Ordered.freeze_tag (j:=n*4) tag he
  obtain ⟨h₀,h₀',_⟩ := Cube.pr_exists ((eps_pos _).trans_le hv)
  refine ⟨offset Z s.1 t.1 h₀,offset Z s.2 t.2 h₀,_,hv,?_⟩
  intro h ha
  have hd (k : Fin 4) : defect Z (arguments s t h k) = defect Z (arguments s t h₀ k) :=
    hi _ _ (congrFun (e.injective (ha.1.trans h₀'.symm)) k)
  have h₁ : defect Z (pair s.1 t.1 h) = defect Z (pair s.1 t.1 h₀) := hd 0
  have h₂ : defect Z (pair s.2 t.2 h) = defect Z (pair s.2 t.2 h₀) := hd 1
  have h₃ : defect Z (cross h) = defect Z (cross h₀) := hd 2
  have h₄ : defect Z (halfPair h) = defect Z (halfPair h₀) := hd 3
  exact ⟨ha.2,by rw [offset,offset,h₁,h₃,h₄],by rw [offset,offset,h₂,h₃,h₄]⟩

lemma frozen {T : Tri m} {V : Index p → Form m} (hp : 2 < p)
    (hV : Leading Z T V) (s t h : Index p) {b c : Vec m}
    (hb : offset Z s.1 t.1 h = b) (hc : offset Z s.2 t.2 h = c) :
    diag (proper V s) t h = replace Z T (proper V s) t h b c := by
  unfold diag diff replace
  congr 1
  apply LinearMap.ext
  intro l
  rw [hV.proper_eq]
  change T l (edge Z s.1 (last t.1 h)) (edge Z s.2 (last t.2 h)) = _
  rw [last_edge hp,last_edge hp,hb,hc]
  rfl

#print axioms last_edge
#print axioms freeze
#print axioms frozen
end Cyclic.Orders.NearFour.Exact.Test
end
