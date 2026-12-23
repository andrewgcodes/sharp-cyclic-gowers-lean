import OrdersDropMetricControl
import OrdersDropMetricFreeze

noncomputable section
namespace Cyclic.Orders.Drop.Metric
open Finset Module Sharp Cube Ordered Coefficients Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  {m r n d e a L t l N q : ℕ} {B : Balls V} {A : Finset V} {F : H → Tab m r H V}
  {P : Fin e → V} {T : Tab m r H (X d)} {S : H → Prop} {M : H → Mat d V}

lemma enlarge (h : Eq5 B A t n L F P T S M) (hn : n ≤ N) (ht : t ≤ q) (hl : L ≤ l) :
    Eq5 B A q N l F P T S M := by
  have hb : ∀ x, Thick B t (RBox L P) x → Thick B q (RBox l P) x :=
    fun _ hx => hx.mono ht (fun _ h => h.mono hl)
  refine ⟨h.dim.trans hl,h.width.trans hl,fun i => (h.sources i).mono hl,
    ⟨h.code.1.mono hn,fun p => (h.code.2.1 p).mono hn hl,
      fun p x z => (h.code.2.2 p x z).bits_mono hl⟩,fun a => (h.cols a).mono hl,
    (emono hn).trans h.pop,fun a ha => (h.fit a ha).mono hn hb,?_⟩
  obtain ⟨G,hG⟩ := h.palette
  let u : Ordered.Idx n ↪ Ordered.Idx N := Fin.castLEEmb (Nat.pow_le_pow_right (by decide) hn)
  refine ⟨Function.extend u G (fun _ => 0),fun x y => ?_⟩
  obtain ⟨i,hi⟩ := hG x y
  exact ⟨u i,by rw [u.injective.extend_apply]; exact hi.mono hn hb⟩

lemma assemble (hB : Short.Lift.Stable B) (hn : 2 ≤ n)
    (h : Eq5 B A t n L F P T S M) (ha : 3*L+2 ≤ a)
    (take : ∀ D : Mat d V, Cost (combined B t L P) m r (16*n) (readout T D) →
      Nonempty (Cert B t a N P T D))
    (hN : 18*n ≤ N) (ht : t ≤ q) (hcost : charge a t + d*charge a t ≤ q)
    (hw : width e d ≤ l) (hs : 3*L+2 ≤ l) (hc : (test a)^5 ≤ l)
    (hx : endBits (anchor a) ≤ l) :
    Eq6 B A q N l F P T S M := by
  have ha' : 2 ≤ a := by omega
  have hd : d ≤ a := h.dim.trans (by omega)
  have hu := (test_ge a).trans (anchor_ge a)
  obtain ⟨W,Q,j,f,g,k,hW,hQ,hS,hf,hg,hk,he⟩ :=
    frozen hB hn (ha'.trans hu) (hd.trans hu) h (charge a t)
  let c₁ := fun x => Classical.choice (take (f x) (hf x))
  let c₂ := fun x => Classical.choice (take (g x) (hg x))
  let c₃ := fun x => Classical.choice (take (k x) (hk x))
  have hj (w : Trio H) := three ha' hd (c₁ w.1) (c₂ w.2.1) (c₃ w.2.2)
    (W (total w)) ((column_sum h.cols w).mono ha) (D':=sumMap M (move w j))
  have hsel (w : Trio H) : ∃ J₁ J₂ J₃ : Mat d V,
      Columns l A J₁ ∧ Columns l A J₂ ∧ Columns l A J₃ ∧
      (Q w → (c₁ w.1).C.ker ≤ J₁.ker ∧ (c₂ w.2.1).C.ker ≤ J₂.ker ∧
        (c₃ w.2.2).C.ker ≤ J₃.ker ∧
        ∀ i, Thick B q (RBox l (W (total w))) ((sumMap M w - J₁ - J₂ - J₃) (Pi.single i 1))) := by
    by_cases hq : Q w
    · obtain ⟨z,z'⟩ := he w hq
      obtain ⟨J₁,J₂,J₃,h₁,h₂,h₃,hc₁,hc₂,hc₃,hr⟩ := hj w z z'
      exact ⟨J₁,J₂,J₃,hc₁.mono hc,hc₂.mono hc,hc₃.mono hc,fun _ =>
        ⟨h₁,h₂,h₃,fun i => (hr i).mono hcost (fun _ h => h.mono hx)⟩⟩
    · have h0 : Columns l A (0 : Mat d V) := fun _ => Uses.zero _ _
      exact ⟨0,0,0,h0,h0,h0,fun hv => (hq hv).elim⟩
  choose J₁ J₂ J₃ hj₁ hj₂ hj₃ hj' using hsel
  have h' := enlarge h (show n ≤ N by omega) ht (show L ≤ l by omega)
  refine ⟨h',⟨⟨Q,(emono hN).trans hQ,fun a b c => hS (a,b,c),_,hw,W,
    fun u i => (hW u i).mono hs,fun _ => 0,
    fun a => (c₁ a).C,fun b => (c₂ b).C,fun c => (c₃ c).C,
    fun a => (c₁ a).cheap,fun b => (c₂ b).cheap,fun c => (c₃ c).cheap,J₁,J₂,J₃,
    fun a b c hw => (hj' (a,b,c) hw).1,fun a b c hw => (hj' (a,b,c) hw).2.1,
    fun a b c hw => (hj' (a,b,c) hw).2.2.1,?_,h'.cols,fun _ _ => Uses.zero _ _,hj₁,hj₂,hj₃⟩⟩⟩
  intro a b c hq i
  rw [sub_zero]
  exact (hj' (a,b,c) hq).2.2.2 i

end Cyclic.Orders.Drop.Metric
end
