import OrdersShortCentralComm
import OrdersShortIdealCut

/-! The rational subspace used for promotion. It is contained in
every small-codimension ideal. Inside the central part of the second
layer only finitely many such ideals are needed, at most the dimension
of that layer. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Finset Module Cyclic.Sharp.Vertical
open scoped Classical commutatorElement
set_option autoImplicit false
variable {d R S : ℕ} {G : Model d} {D K W : Submodule ℚ (VecQ d)}

variable (G)
def promotionSpace (S : ℕ) : Submodule ℚ (VecQ d) :=
  (G.layerQ 2 ⊓ G.centerQ) ⊓ sInf (G.smallIdeals S)

lemma promotion_le_layer (S : ℕ) : G.promotionSpace S ≤ G.layerQ 2 :=
  inf_le_left.trans inf_le_left

lemma promotion_central (S : ℕ) : G.Central (G.promotionSpace S) :=
  G.central_centerQ.mono (inf_le_left.trans inf_le_right)

lemma promotion_ideal (S : ℕ) : G.ideal (G.promotionSpace S) := (G.promotion_central S).ideal

lemma promotion_le (hW : G.ideal W) (h : finrank ℚ (VecQ d ⧸ W) ≤ S) :
    G.promotionSpace S ≤ W := inf_le_right.trans (sInf_le (show W ∈ G.smallIdeals S from ⟨hW,h⟩))

lemma promotion_exp (S : ℕ) (x : Vec d) {y : Vec d} (hy : y ∈ realSpace (G.promotionSpace S)) :
    G.exp (x+y) = G.mul (G.exp x) (G.exp y) := (G.promotion_central S).add x hy

lemma promotion_invariant {f : G.Space → ℂ} (hW : G.ideal W) (h : finrank ℚ (VecQ d ⧸ W) ≤ S)
    (hf : G.invariantBy W f) : G.invariantBy (G.promotionSpace S) f :=
  fun x hx => hf x (realSpace_mono (G.promotion_le hW h) hx)

theorem promotion_cut (hK : G.ideal K) (hc : G.CentralizesSecond K)
    (hk : finrank ℚ (VecQ d ⧸ K) ≤ R) (hv : finrank ℚ (G.layerQ 2) ≤ R) (S : ℕ) :
    ∃ A : Finset (Submodule ℚ (VecQ d)), (↑A : Set _) ⊆ G.smallIdeals S ∧ A.card ≤ R ∧
      (G.layerQ 2 ⊓ G.centerQ) ⊓ A.inf id = G.promotionSpace S ∧
      G.ideal (K ⊓ A.inf id) ∧ finrank ℚ (VecQ d ⧸ (K ⊓ A.inf id)) ≤ R + R*S ∧
      ∀ x y, G.log x ∈ realSpace (K ⊓ A.inf id) → G.log y ∈ realSpace K →
        G.log (G.comm x y) ∈ realSpace (G.promotionSpace S) := by
  have hd : finrank ℚ (G.layerQ 2 ⊓ G.centerQ : Submodule ℚ (VecQ d)) ≤ R :=
    (Submodule.finrank_mono inf_le_left).trans hv
  obtain ⟨A,hA,ha,he,ht,hb⟩ := ideal_cut hK hk hd S
  refine ⟨A,hA,ha,he,ht,hb,?_⟩
  intro x y hx hy
  have hx' := realSpace_mono (show K ⊓ A.inf id ≤ K from inf_le_left) hx
  have hsub := realSpace_mono (show K ⊓ A.inf id ≤ A.inf id from inf_le_right) (ht.comm_log hx y)
  rw [promotionSpace,← he,realSpace_inf,realSpace_inf]
  exact ⟨⟨(G.log_mem_layerQ 2 _).mpr (G.level_comm (G.level_one _) (G.level_one _)),
    G.comm_log_mem_centerQ hK hc hx' hy⟩,hsub⟩

theorem promotion (hK : G.ideal K)
    (hc : ∀ x y, G.log x ∈ realSpace K → G.level 2 y → G.mul x y = G.mul y x)
    (hk : finrank ℚ (VecQ d ⧸ K) ≤ R) (hv : finrank ℚ (G.layerQ 2) ≤ R) (S : ℕ) :
    ∃ N T : Submodule ℚ (VecQ d), G.ideal N ∧ N ≤ G.layerQ 2 ∧
      (∀ x y, y ∈ realSpace N → G.mul x (G.exp y) = G.mul (G.exp y) x) ∧
      (∀ W, G.ideal W → finrank ℚ (VecQ d ⧸ W) ≤ S → N ≤ W) ∧
      G.ideal T ∧ T ≤ K ∧ finrank ℚ (VecQ d ⧸ T) ≤ R+R*S ∧
      ∀ x y, G.log x ∈ realSpace T → G.log y ∈ realSpace K → G.log (G.comm x y) ∈ realSpace N := by
  obtain ⟨A,_,_,_,ht,hb,he⟩ := G.promotion_cut hK hc hk hv S
  exact ⟨G.promotionSpace S,K ⊓ A.inf id,G.promotion_ideal S,G.promotion_le_layer S,
    G.promotion_central S,fun _ => G.promotion_le,ht,inf_le_left,hb,he⟩

#print axioms promotion_exp
#print axioms promotion_invariant
#print axioms promotion_cut
#print axioms promotion
end Cyclic.Orders.Nil.Model
end
