import OrdersResponseJoint

/-! The density and chart constants precede the private menu budget.
In particular the pair measurements do not charge the side length
of the private boxes to the number of replicas. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Freiman Separate)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

open Cube (pr)
open Denom.Exact
variable {V : Type} [AddCommGroup V] [Module ℝ V] {k p : ℕ}

def Prepared (n l : ℕ) (D : Point (ZMod p) → Prop) (F : Point (ZMod p) → V) :=
  Separate3 D F ∧
  (∃ j ≤ n, ∃ m ≤ l, Plane j m D F) ∧
  (∃ j ≤ n, ∃ m ≤ l, Plane j m (forward D) (forward F)) ∧
  (∃ j ≤ n, ∃ m ≤ l, Plane j m (forward (forward D)) (forward (forward F)))

omit [Module ℝ V] in
theorem Decomposition.restrict {D E : Point (ZMod p) → Prop} {F : Point (ZMod p) → V}
    {v R S T} (h : Decomposition D F v R S T) (he : ∀ z, E z → D z) :
    Decomposition E F v R S T := by
  refine ⟨shrink h.first ?_,shrink h.second ?_,shrink h.third ?_,fun z hz => h.eq _ (he _ hz)⟩
  · rintro z ⟨a,ha⟩; exact ⟨a,he _ ha⟩
  · rintro z ⟨b,hb⟩; exact ⟨b,he _ hb⟩
  rintro z ⟨c,hc⟩; exact ⟨c,he _ hc⟩

set_option maxHeartbeats 800000 in
theorem prepare (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ B : ℕ, 1 ≤ B → ∃ K N : ℕ,
    ∀ t : ℕ, 2 ≤ t → N ≤ t → ∃ M : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], M ≤ p →
    ∀ {D : Point (ZMod p) → Prop} {F : Point (ZMod p) → V},
      eps (A*t^b) ≤ pr D → Separate3 D F →
    ∃ D₀, (∀ z, D₀ z → D z) ∧ eps (C*t^b) ≤ pr D₀ ∧ Prepared (C*t^b) (C*t^(b+1)) D₀ F ∧
    ∀ {Y : Type} [Fintype Y] {d : ℕ}, d ≤ B*(t^b)^3 →
    ∀ (μ : Law Y) (P : Y → Point (ZMod p) → Fin d → V),
    ∃ (r : Y → ℕ) (U : ∀ y, Fin (r y) → V)
      (E : Point (ZMod p) → Prop) (v : Fin (draws b) → Point (ZMod p))
      (R S T : Fin (draws b) → ZMod p → ZMod p → V),
      (∀ y, r y ≤ K*(1+d*t)) ∧ eps (C*t^b) ≤ pr E ∧
      JointCharts (C*t^b) (C*t^(b+1)) E R S T ∧
      (∀ j, Decomposition E F (v j) (R j) (S j) (T j)) ∧
      (∀ a, E a → ∀ j, D₀ a ∧ D₀ (a+v j)) ∧
      ∀ a, E a → 4/5 ≤ μ.probability (fun y =>
        Included (fun j => P y (a + v j)) (U y) (B*t^b) (t^b)) := by
  obtain ⟨J,hJ,H⟩ := planes (V:=V) b hb A ha
  have hcost : 1 ≤ pay (draws b) * J := Nat.mul_pos (by unfold pay;omega) hJ
  obtain ⟨L,hL,H'⟩ := joint_charts (V:=V) b hb _ hcost (draws b)
  let C := J+L
  refine ⟨C,by unfold C;omega,fun B hB => ?_⟩
  obtain ⟨K,N,_,hK⟩ := vector_capacity (V:=V) b hb B hB
  refine ⟨K,N,fun t ht hN => ?_⟩
  obtain ⟨M,hM⟩ := H t ht
  obtain ⟨M',hM'⟩ := H' t ht
  refine ⟨max M M',?_⟩
  intro p _ hp D F hd hf
  obtain ⟨D₀,hD,h₀,hsep,⟨j,hj,Hj⟩,⟨l,hl,Hl⟩,⟨m,hm,Hm⟩⟩ :=
    hM (le_of_max_le_left hp) hd hf
  have hle (i a) (hi : i ≤ J) := Nat.mul_le_mul_right (t^a) (hi.trans (Nat.le_add_right J L))
  refine ⟨D₀,hD,(eps_le (hle J b le_rfl)).trans h₀,
    ⟨hsep,⟨_,hle j b hj,_,hle j (b+1) hj,Hj⟩,⟨_,hle l b hl,_,hle l (b+1) hl,Hl⟩,
      ⟨_,hle m b hm,_,hle m (b+1) hm,Hm⟩⟩,?_⟩
  intro Y _ d hd' μ P
  obtain ⟨Z,inst,_,_,hZ⟩ := responses (draws b) hsep h₀
  choose r U hr hU using fun y =>
    hK t ht hN (I:=Subtype Z) hd' (Nat.zero_le _) (fun x => P y x) (Fin.elim0 : Fin 0 → V)
  let W := fun (a : Fin (draws b) → Point (ZMod p)) y =>
    Included (fun i => P y (a i)) (U y) (B*t^b) (t^b)
  have hw : 9/10 ≤ pr (fun z : Fin (draws b) → Subtype Z =>
      4/5 ≤ μ.probability (W (fun i => (z i).val))) := by
    refine high_rows (fun (z : Fin (draws b) → Subtype Z) => W (fun i => (z i).val))
      μ fun y => (hU y).trans (Cube.pr_mono ?_)
    intro z hz f hf
    exact hz f (fun i => ⟨f,0,hf i,IBox.zero _ _,add_zero _⟩)
  obtain ⟨E,v,R,S,T,hE,hW,hT,hD'⟩ := hZ (fun a => 4/5 ≤ μ.probability (W a)) hw
  have hh := (retained_bound (Nat.mul_pos hJ (Nat.one_le_pow b t (by omega)))).trans hE
  rw [← Nat.mul_assoc] at hh
  obtain ⟨E',hE',he',⟨⟨a,ha,c,hc,h₁⟩,⟨a',ha',c',hc',h₂⟩,⟨a'',ha'',c'',hc'',h₃⟩⟩⟩ :=
    hM' (le_of_max_le_right hp) hh hT
  have he₀ := Nat.mul_le_mul_right (t^b) (Nat.le_add_left L J)
  have he₁ := Nat.mul_le_mul_right (t^(b+1)) (Nat.le_add_left L J)
  exact ⟨r,U,E',v,R,S,T,hr,(eps_le he₀).trans he',
    ⟨⟨_,ha.trans he₀,_,hc.trans he₁,h₁⟩,⟨_,ha'.trans he₀,_,hc'.trans he₁,h₂⟩,
      ⟨_,ha''.trans he₀,_,hc''.trans he₁,h₃⟩⟩,fun j => (hT j).restrict hE',
    fun z hz => hD' z (hE' _ hz),fun z hz => hW z (hE' _ hz)⟩

#print axioms prepare
end Cyclic.Orders.Joint.Response
end
