import OrdersContrastEvaluate

/-! A common stable Freiman restriction for a chosen
axis, charged on the triple measure. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open NearFour (Vec Lifts Freiman Realizes StableGrid)
open NearFour.Slope (alt4 Quad)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
namespace Refine
open TripleSlope (turn entry)
variable {p d n v : ℕ} [NeZero p] {X : ZMod p → Vec d} {D : Point (ZMod p) → Prop}



def used (D : Point (ZMod p) → Prop) (i : Fin 3) (x : ZMod p) :=
  ∃ z, D z ∧ entry i z = x

def Good (X : ZMod p → Vec d) (n : ℕ) (D : Point (ZMod p) → Prop) (i : Fin 3) :=
  Freiman (used D i) X ∧ Joint.Chart.marked X n (used D i)

omit [NeZero p] in
theorem Good.restrict {i : Fin 3} {S : Point (ZMod p) → Prop}
    (h : Good X n D i) (he : ∀ z, S z → D z) : Good X n S i := by
  have hh : ∀ x, used S i x → used D i x := by
    rintro x ⟨z,hz,rfl⟩
    exact ⟨z,he z hz,rfl⟩
  exact ⟨fun a b c d ha hb hc hd => h.1 _ _ _ _ (hh a ha) (hh b hb) (hh c hc) (hh d hd),
    fun a ha b hb => h.2 _ (hh a ha) _ (hh b hb)⟩

theorem side (hz : Lifts n X) (hs : StableGrid n X) (i : Fin 3)
    (hp : eps v ≤ pr D) :
    ∃ E, (∀ z, E z → D z) ∧ eps (v+n+n+(2*n+4)) ≤ pr E ∧ Good X n E i := by
  obtain ⟨P,hP,he⟩ := Joint.Chart.stable_part hz hs (D ∘ turn i)
  have hu := hp.trans_eq (Cube.pr_equiv (turn i) D).symm
  have ht : eps (v+n+n) ≤ pr (fun z => D (turn i z) ∧ P z.1) := by
    refine le_trans ?_ he
    rw [Ordered.eps_add',Ordered.eps_add']
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hu (eps_pos _).le) (eps_pos _).le
  obtain ⟨c,hc⟩ := NearFour.Exact.freiman_color hz
  obtain ⟨j,hj⟩ := Ordered.freeze_tag (j:=2*n+4) (fun z => c z.1) ht
  let E := fun z => D z ∧ P (entry i z) ∧ c (entry i z) = j
  have ha : ∀ x, used E i x → P x ∧ c x = j := by
    rintro x ⟨z,hz,rfl⟩
    exact hz.2
  refine ⟨E,fun _ h => h.1,?_,?_,fun a h b h' => hP _ (ha a h).1 _ (ha b h').1⟩
  · rw [← Cube.pr_equiv (turn i) E]
    refine hj.trans (Cube.pr_mono ?_)
    rintro z ⟨hx,hy,hz'⟩
    simp only [E,entry,Equiv.symm_apply_apply]
    exact ⟨hy,hz',hx⟩
  intro a b c d h₁ h₂ h₃ h₄
  exact hc j a b c d (ha _ h₁).2 (ha _ h₂).2 (ha _ h₃).2 (ha _ h₄).2

#print axioms side
end Refine
end Cyclic.Orders.Joint.Response
end
