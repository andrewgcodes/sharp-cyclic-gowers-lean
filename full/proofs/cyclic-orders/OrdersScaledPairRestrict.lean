import OrdersMeetChainFifth
import OrdersBothJoin

/-! Select companion pairs with enough completions
in the omitted coordinate. Any further restriction within this
set has the prescribed pullback to actual triples. -/
noncomputable section
namespace Cyclic.Orders.Joint.ScaledPair
open Finset Sharp
open Cube (pr pr_mono)
open NearFour.Metric (Close balls)
open NearFour.Slope (Quad alt4)
open NearFour (Vec)
open Coefficients (chain lines)
open Ordered (Idx Row)
open Response (Point)
open Response.Return.Anchored.Plan.Packet (point)
open Response.TripleSlope (turn companion on_line)
open Response.Refine (Chosen shadow)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p d n m v k l r b a : ℕ} [NeZero p]
    {E G : Type} [NormedAddCommGroup E] [AddCommGroup G]
    {π : E →+ G} {D : Point (ZMod p) → Prop} {i : Fin 3} {f : ZMod p → ZMod p → G}

section
abbrev Pair (p : ℕ) := ZMod p × ZMod p

def Section (D : Point (ZMod p) → Prop) (i : Fin 3) (z : Pair p) (x : ZMod p) :=
  D (point i z.1 z.2 x)

def dense (v : ℕ) (D : Point (ZMod p) → Prop) (i : Fin 3) (z : Pair p) :=
  eps v ≤ pr (Section D i z)

def shift (i : Fin 3) : Pair p × ZMod p ≃ Point (ZMod p) :=
  (Equiv.prodComm ..).trans (turn i)

lemma many (i : Fin 3) (hv : 1 ≤ v) (hD : eps v ≤ pr D) :
    eps (2*v) ≤ pr (dense (2*v) D i) := by
  apply Return.many (Section D i) hv
  exact hD.trans_eq (Ordered.pr_bij (shift i) D).symm

lemma supported {z : Pair p} (hz : dense v D i z) : shadow D i z.1 z.2 :=
  Cube.pr_exists ((eps_pos _).trans_le hz)

theorem pull {S : Pair p → Prop} (hs : ∀ z, S z → dense v D i z)
    (hp : eps n ≤ pr S) :
    eps (n+v) ≤ pr (fun z => D z ∧ S (companion i z)) := by
  rw [← Ordered.pr_bij (shift i)]
  refine (Return.join S (fun z x => S z ∧ Section D i z x) hp ?_).trans (pr_mono ?_)
  · intro z hz
    exact (show eps v ≤ pr (Section D i z) from hs z hz).trans (pr_mono fun _ h => ⟨hz,h⟩)
  intro z hz
  exact ⟨hz.2,(on_line i z.1 z.2).1.symm ▸ hz.1⟩

#print axioms many
#print axioms pull
end

/-! The actual two directional bounds imply the hereditary line test with the same metric radius. -/
section
def pack (p : ℕ) : (Fin 2 → ZMod p) ≃ Pair p where
  toFun z := (z 0,z 1)
  invFun z := ![z.1,z.2]
  left_inv z := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

def row (f : ZMod p → ZMod p → G) (z : Fin 2 → ZMod p) := f (z 0) (z 1)

def rangeBalls (π : E →+ G) (m : ℕ) := (balls π).scaled (2^m)

lemma unit_ball {x : G} (hx : Close π (2^m) x) : (rangeBalls π m).near 1 x := by
  change Close π (↑((2:ℕ)^m*1)) x
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,mul_one] using hx

theorem along (h : Chosen π m D i f) :
    lines n ((rangeBalls π m).near 1) (dense v D i ∘ pack p) (row f) := by
  intro j e he l _ S hS hp
  have h₀ (x) (hx : S x) : shadow D i (e x 0) (e x 1) := supported (hS x hx)
  apply (eps_le (show 4*l ≤ 8*l by omega)).trans
  refine (Total.abundant S hp).trans (pr_mono ?_)
  rintro ⟨a,b,c⟩ ⟨ha,hb,hc,hd⟩
  refine ⟨ha,hb,hc,hd,unit_ball ?_⟩
  have h₁ := h₀ a ha
  have h₂ := h₀ b hb
  have h₃ := h₀ c hc
  have h₄ := h₀ (a+b-c) hd
  fin_cases j
  · have h₀ (x) : e x 0 = x := he.1 x
    have h' (x) := he.2 1 (by decide) x
    simp only [row, Function.comp_apply,h₀,h'] at h₁ h₂ h₃ h₄ ⊢
    exact h.1 (e 0 1) (a,b,c) ⟨h₁,h₂,h₃,h₄⟩
  · have h₀ (x) : e x 1 = x := he.1 x
    have h' (x) := he.2 0 (by decide) x
    simp only [row, Function.comp_apply,h₀,h'] at h₁ h₂ h₃ h₄ ⊢
    exact h.2 (e 0 0) (a,b,c) ⟨h₁,h₂,h₃,h₄⟩

#print axioms along
end

/-! Obtain an ordered table on the full pair and
retain exact agreement on the original triples. The new table
has a finite alphabet contained in bounded combinations of
actual values. -/
section
theorem total :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {p v m : ℕ} [NeZero p], 1 ≤ v →
    ∀ {E G : Type} [NormedAddCommGroup E] [AddCommGroup G] {π : E →+ G}
      {D : Point (ZMod p) → Prop} {i : Fin 3} {f : ZMod p → ZMod p → G},
      eps v ≤ pr D → Chosen π m D i f →
      ∃ (g : Row 2 (ZMod p) G) (S : Pair p → Prop),
        chain (rangeBalls π m) 2 (C*(2*v)) g ∧
        (∀ x, g x ∈ Coefficients.alphabet (Cube.values (row f)) 2) ∧
        eps (C*(2*v)) ≤ pr S ∧
        (∀ z, S z → dense (2*v) D i z ∧ g ((pack p).symm z) = f z.1 z.2) := by
  obtain ⟨C,hC,h⟩ := Coefficients.fit 2
  refine ⟨C,hC,?_⟩
  intro p v m _ hv E G _ _ π D i f hp hf
  have h₀ : eps (2*v) ≤ pr (dense (2*v) D i ∘ pack p) :=
    (many i hv hp).trans_eq (Ordered.pr_bij (pack p) _).symm
  obtain ⟨g,hg,hS,hval⟩ := h (by omega : 2 ≤ 2*v) (rangeBalls π m)
    _ (row f) (Cube.values (row f)) h₀ (along hf) (fun x _ => Cube.value_mem _ _)
  refine ⟨g,fun z => dense (2*v) D i z ∧ g ((pack p).symm z) = f z.1 z.2,
    hg,hval,?_,fun _ hz => hz⟩
  rw [← Ordered.pr_bij (pack p)]
  simp only [Equiv.symm_apply_apply]
  exact hS

#print axioms total
end

/-! Once the pair table is selected, keep any
agreement subset intersecting the retained original pairs.
Every such subset pulls back with an explicit density bound. -/
section
structure Extension (π : E →+ G) (v n m : ℕ) (D : Point (ZMod p) → Prop) (i : Fin 3)
    (f : ZMod p → ZMod p → G) where
  g : Row 2 (ZMod p) G
  S : Pair p → Prop
  regular : chain (rangeBalls π m) 2 n g
  mass : eps n ≤ pr S
  same : ∀ z, S z → dense v D i z ∧ g ((pack p).symm z) = f z.1 z.2

theorem Extension.keep (X : Extension π v n m D i f)
    {Z : Pair p → Prop} (hZ : ∀ z, Z z → X.S z) (hz : eps k ≤ pr Z) :
    ∃ D' : Point (ZMod p) → Prop, (∀ x, D' x → D x) ∧ eps (k+v) ≤ pr D' ∧
    ∀ x, D' x → Z (companion i x) ∧ X.g ((pack p).symm (companion i x)) =
      f (companion i x).1 (companion i x).2 := by
  have h := pull (i:=i) (D:=D) (v:=v) (fun z ht => (X.same z (hZ z ht)).1) hz
  exact ⟨_,fun _ hx => hx.1,h,fun _ hx => ⟨hx.2,(X.same _ (hZ _ hx.2)).2⟩⟩

#print axioms Extension.keep
end

end Cyclic.Orders.Joint.ScaledPair
end
