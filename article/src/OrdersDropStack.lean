import OrdersDropUnary
import OrdersDropLinear

noncomputable section
namespace Cyclic.Orders.Drop
open Finset Module Sharp Cube Ordered
open scoped Classical BigOperators
set_option autoImplicit false

variable {H U V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup U] [Module ℚ U] {m r n t l s D : ℕ}
  {T : Tab m r H U} {A : H → Prop} {M : H → U →ₗ[ℚ] V}

omit [AddCommGroup H] [Fintype H] in
lemma stacked (f : Fin s → U →ₗ[ℚ] V) (hf : ∀ i, E m r l (readout T (f i))) :
    E m r (s*l) (fun p x z i => f i (T p x z)) := by
  induction s with
  | zero =>
    convert E.zero (H:=H) (V:=Fin 0 → V) (m:=m) (r:=r) (l:=0*l) using 1
  | succ s ih =>
    have ht := ih (fun i => f i.succ) (fun i => hf i.succ)
    rw [Nat.succ_mul,add_comm (s*l) l]
    convert ((hf 0).prod ht).map
      (Fin.consLinearEquiv ℚ (fun _ : Fin (s+1) => V)).toLinearMap using 1
    funext p x z i
    change f i (T p x z) = (Fin.cons (f 0 (T p x z)) (fun j : Fin s =>
      f j.succ (T p x z)) : Fin (s+1) → V) i
    exact Fin.cases rfl (fun _ => rfl) i

lemma gather (d : Data n t T A M) (i : Ordered.Idx n × Ordered.Idx n)
    (j : Fin s → H × H) (Q : Trio H → Prop) (hQ : eps l ≤ pr Q)
    (hq : ∀ w, Q w → d.good i w ∧ ∀ k, d.good i (move w (j k)))
    (hc : ∀ w w', Q w → Q w' → ∀ k, d.tag (j k) w = d.tag (j k) w') :
    ∃ f g h : H → U →ₗ[ℚ] (Fin s → V),
      (∀ a, E m r (s*(6*n+10*t)) (readout T (f a))) ∧
      (∀ b, E m r (s*(6*n+10*t)) (readout T (g b))) ∧
      (∀ c, E m r (s*(6*n+10*t)) (readout T (h c))) ∧
      ∀ w, Q w → ∀ v, f w.1 v = 0 → g w.2.1 v = 0 → h w.2.2 v = 0 →
        ∀ k, sumMap M w v = sumMap M (move w (j k)) v := by
  obtain ⟨w₀,hw₀⟩ := pr_exists ((epos l).trans_le hQ)
  choose f g h hf hg hh he using fun k => d.unary i Q w₀ hw₀ (j k)
    (fun w hw => ⟨(hq w hw).1,(hq w hw).2 k,hc w w₀ hw hw₀ k⟩)
  refine ⟨fun a => LinearMap.pi (fun k => f k a),fun b => LinearMap.pi (fun k => g k b),
    fun c => LinearMap.pi (fun k => h k c),
    fun a => stacked _ (fun k => hf k a),fun b => stacked _ (fun k => hg k b),
    fun c => stacked _ (fun k => hh k c),fun w hw v a b c k => ?_⟩
  have ha : f k w.1 v = 0 := congrFun a k
  have hb : g k w.2.1 v = 0 := congrFun b k
  have hc' : h k w.2.2 v = 0 := congrFun c k
  apply sub_eq_zero.mp
  exact (LinearMap.congr_fun (he k w hw) v).trans
    (by simp [ha,hb,hc'])

lemma makeControls (d : Data n t T A M) (i : Ordered.Idx n × Ordered.Idx n)
    (j : Fin s → H × H) (Q : Trio H → Prop) (hQ : eps l ≤ pr Q)
    (hq : ∀ w, Q w → d.good i w ∧ ∀ k, d.good i (move w (j k)))
    (hc : ∀ w w', Q w → Q w' → ∀ k, d.tag (j k) w = d.tag (j k) w')
    (ref : H → U →ₗ[ℚ] V) (W : H → Submodule ℚ V) (hW : ∀ u, finrank ℚ (W u) ≤ D)
    (h : ∀ w, Q w → ∀ v, (∀ k, sumMap M w v = sumMap M (move w (j k)) v) →
      (sumMap M w - ref (total w)) v ∈ W (total w))
    (hl : s*(6*n+10*t) ≤ l)
    (he' : ∀ w, Q w → (∃ w', ref (total w) = sumMap M w' ∧ total w' = total w ∧
        A w'.1 ∧ A w'.2.1 ∧ A w'.2.2) ∧ E m r (4*n+6*t) (readout T (sumMap M w - ref (total w)))) :
    ∃ C : Controls (Fin s → V) l D T A M,
      ∀ w, C.P w → (∃ w', C.ref (total w) = sumMap M w' ∧ total w' = total w ∧
        A w'.1 ∧ A w'.2.1 ∧ A w'.2.2) ∧ E m r (4*n+6*t) (readout T (sumMap M w - C.ref (total w))) := by
  obtain ⟨f,g,h',hf,hg,hh,he⟩ := gather d i j Q hQ hq hc
  have hu (w : Trio H) : ∃ J K L : U →ₗ[ℚ] V, Q w →
      (f w.1).ker ≤ J.ker ∧ (g w.2.1).ker ≤ K.ker ∧ (h' w.2.2).ker ≤ L.ker ∧
      ∀ v, (sumMap M w - ref (total w) - J - K - L) v ∈ W (total w) := by
    by_cases hw : Q w
    · obtain ⟨J,K,L,hj⟩ := splitThree (sumMap M w - ref (total w)) (W (total w))
        (f w.1) (g w.2.1) (h' w.2.2) (fun v ha hb hc' => h w hw v (he w hw v ha hb hc'))
      exact ⟨J,K,L,fun _ => hj⟩
    · exact ⟨0,0,0,fun h => (hw h).elim⟩
  choose J K L hj using hu
  exact ⟨⟨Q,hQ,fun a b c hw => (hq (a,b,c) hw).1.1,W,hW,ref,f,g,h',
    fun a => (hf a).mono hl,fun b => (hg b).mono hl,fun c => (hh c).mono hl,
    J,K,L,fun a b c hw => (hj (a,b,c) hw).1,fun a b c hw => (hj (a,b,c) hw).2.1,
    fun a b c hw => (hj (a,b,c) hw).2.2.1,fun a b c hw => (hj (a,b,c) hw).2.2.2⟩,he'⟩

end Cyclic.Orders.Drop
end
