import OrdersReturnNearFourCorners

/-! Freeze the three own shifts, three new partners and one total.
Only four output lists are needed afterwards. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false
namespace PairProof
variable {n l j r s m d p b t e k A C L : ℕ}
variable {H X Y V : Type}

open Denom.Exact (IBox)
open Rect (Tri rot fixBox Samples)
variable [NeZero p] {Y : ZMod p → Vec r} {B : AxisFamily n Y}
  {F : ZMod p → ZMod p → ℝ}

lemma pay_four (e : ℕ) (A B C D : Vec d) :
    ∃ U : Vec (d+d+d+d), Included e A U ∧ Included e B U ∧ Included e C U ∧ Included e D U := by
  have left {r s : ℕ} {A : Vec r} (B : Vec s) {x : ℝ} (h : IBox e A x) :
      IBox e (Fin.append A B) x := by
    simpa only [add_zero] using h.append (IBox.zero B e)
  exact ⟨Fin.append (Fin.append (Fin.append A B) C) D,fun _ h => left D (left C (left B h)),
    fun _ h => left D (left C (h.right A)),fun _ h => left D (h.right _),fun _ h => h.right _⟩

def values (B : AxisFamily n Y) (s : ZMod p → Slot p j) :
    ZMod p → Fin B.m → ℕ → ℝ := fun x => unaryValue B (s x)

structure Surface (j e : ℕ) (B : AxisFamily n Y) (F : ZMod p → ZMod p → ℝ) (U : Vec d) where
  v : ZMod p
  s : ZMod p → Slot p j
  f : ∀ a, (s a).F = F a
  g : ZMod p → Fin B.m → ℕ → ℝ
  h : ZMod p → Fin B.m → ℕ → ℝ
  w : Fin B.m → ℕ → ℝ
  E : ZMod p × ZMod p → Prop
  pop : eps n ≤ pr E
  live : ∀ a b, E (a,b) → Compatible n e Y U (s a) ∧ Usable B (s a) ∧
    ∀ i t, t ≤ B.M i → IBox (e+5) U
      (values B s a i t + g b i t + h (v-a-b) i t - w i t)

lemma freeze_box {P : Rect.Box (ZMod p) → Prop} (h : eps n ≤ pr P) :
    ∃ (v : ZMod p) (w : Samples (ZMod p)),
      eps n ≤ pr (fun z : ZMod p × ZMod p => P (fixBox v w z.1 z.2)) := by
  have hu : eps n ≤ pr (fun z : Unit × Rect.Box (ZMod p) => P z.2) := by
    rw [Cube.pr_pair (fun (_ : Unit) z => P z),Law.avg_const]; exact h
  obtain ⟨v,w,hp⟩ := Rect.freeze hu
  exact ⟨v,w,Ordered.choose_fibre hp |>.choose_spec⟩

lemma surface (h : TripleTest j l e d F Y) (hn : 1 ≤ n) (hl : 4*n ≤ l)
    (hs : eps n ≤ pr (SplitEvent h B)) :
    ∃ U : Vec (d+d+d+d), Nonempty (Surface j e B F U) := by
  obtain ⟨v,w,hp⟩ := freeze_box hs
  obtain ⟨U,h₀,h₁,h₂,h₃⟩ := pay_four e (h.U v) (h.U (v+w.1.1))
    (h.U (v+w.2.1.1)) (h.U (v+w.2.2.1))
  let s := leg F h.N h.tag₁ h.tag₂ h.tag₃ v w.1.2
  let t := leg F h.N h.tag₂ h.tag₃ h.tag₁ v w.2.1.2
  let u := leg F h.N h.tag₃ h.tag₁ h.tag₂ v w.2.2.2
  let K := fun i (k : ℕ) => (reference n Y (k • B.v i)).eval (h.N v)
  refine ⟨U,⟨⟨v,s,fun _ => rfl,values B t,values B u,K,_,hp,?_⟩⟩⟩
  intro a b hz
  let c := v-a-b
  have hab : a+b+c = v := by unfold c; abel
  have rule := lawAt h hl
  obtain ⟨⟨ha,hb,hc⟩,hparts⟩ := hz
  have hr : BaseTest n e Y U (s a) (t b) (u c) (h.N v) := by
    intro i j k x hi hj hk wi wj wk wx ei ej ek
    have hh := rule a b c ha.1 i j k x hi hj hk wi wj wk wx ei ej ek
    rw [hab] at hh
    exact h₀ _ hh
  have hA : Side e B U (s a) (t b) (u c) (h.N v) :=
    rule.side hab ha h₀ h₁ (hparts 0) rfl rfl rfl rfl
  have hB : Side e B U (t b) (u c) (s a) (h.N v) :=
    rule.next.side (show b+c+a=v by rw [← hab]; abel) hb h₀ h₂ (hparts 1) rfl rfl rfl rfl
  have hC : Side e B U (u c) (s a) (t b) (h.N v) :=
    rule.next.next.side (show c+a+b=v by rw [← hab]; abel) hc h₀ h₃ (hparts 2) rfl rfl rfl rfl
  exact ⟨hA.check,hA.usable,joint hr hn hA hB hC⟩

#print axioms surface
end PairProof
end Cyclic.Orders.NearFour
end
