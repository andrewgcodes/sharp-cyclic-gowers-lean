import OrdersScaleSum

/-! Remove the two slopes and pass to a single coarse function
on the same pair set. The low-density test uses its own smaller
scale in the original chart. -/
noncomputable section
namespace Cyclic.Orders.Joint.Scale
open Finset
open Cube (pr)
open Sharp (eps)
open NearFour (Vec Lifts)
open NearFour.Metric (Close)
open NearFour.Slope (alt4 Quad)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p r d n m : ℕ} {G V : Type} [AddCommGroup G] [AddCommGroup V] [Module ℝ V]
open NearFour.ShortGrid (Coeff)
open Rectify (Long Admissible)
open Chart (Data marked)
variable [NeZero p] {K C v : ℕ} {Z : ZMod p → Vec r}
  {π : Vec d →+ G} {f : ZMod p → ZMod p → G} {P : ZMod p × ZMod p → Prop}
  {F : ZMod p → Coeff r →+ G} {U : ZMod p → Coeff r → G}
  {L : ℝ} (A : Data n K C Z)
variable {a b : ℕ}

def residualCost (v n m : ℕ) :=
  3*(2*v+1)+m+3+n+20*enlargeCost v n+10

lemma bound_residual {q : ℕ} (hr : r ≤ n) (hq : q ≤ 2^(3*(2*v+1))) (m : ℕ) :
    (q:ℝ) * 2^m + (r:ℝ)*((((enlarge v n^2)^10:ℕ):ℝ)*
      (2^(3*(2*v+1)+m+3)+2^(3*(2*v+1)+m+3))) ≤ 2^residualCost v n m ∧
    (q:ℝ) * 2^(m+1) ≤ 2^residualCost v n m := by
  have hq' := Chart.Data.Size.num _ hq
  have h₁ := Chart.Data.Size.num n (hr.trans Nat.lt_two_pow_self.le)
  have he : Chart.Data.Size (enlargeCost v n*2*10) (((enlarge v n^2)^10:ℕ):ℝ) := by
    rw [Nat.cast_pow,Nat.cast_pow]
    exact ((Chart.Data.Size.integer (enlargeCost v n)).power 2).power 10
  have h := Chart.Data.Size.dy (3*(2*v+1)+m+3)
  unfold residualCost
  constructor
  · exact (((hq'.mul (Chart.Data.Size.dy m)).add (h₁.mul (he.mul (h.add h)))).up (by omega)).le
  exact ((hq'.mul (Chart.Data.Size.dy (m+1))).up (by omega)).le

set_option maxHeartbeats 1400000 in
theorem remainder (hz : Lifts n Z) (hC : enlarge v n ^ 7 ≤ C)
    (hp : eps v ≤ pr P)
    (hs : ∀ s t, P (s,t) → ∀ s' t', P (s',t') → ∀ z, NearFour.Realizes Z (t-t') z →
      ‖z‖ ≤ eps n → Z t-Z t'=z)
    (h : Row π m P f A.fine A.coarse F U)
    (h₀ : Coarse π m (fun z => P (z.2,z.1)) A.coarse (Function.swap f))
    (hl : Long π L) (hL : 2^(4*(2*v+1)+m+6) ≤ L) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ 2^(3*(2*v+1)) ∧
    ∃ g : Coeff r → Coeff r → G, ∃ T : ZMod p × ZMod p → Prop,
      (∀ z, T z → P z) ∧ eps (4*(4*(2*v+1))) ≤ pr T ∧
      ∀ x y, T (x,y) → Close π (2^(residualCost v n m+1))
        (s • remove f F A.fine x y - g (A.coarse x) (A.coarse y)) := by
  obtain ⟨hK,hr,hB,hn⟩ := adjust hz v
  let A' := A.later hK hC hn hz
  have hh : 2^(2*v+1)+1 ≤ enlarge v n :=
    (Nat.succ_le_succ (Nat.pow_le_pow_right (by decide) (by omega))).trans hB
  obtain ⟨s,h₁,h₂,ref,T,ht,hp',he⟩ := zero_order A' hK hC hr hh hn hp hs h h₀ hl hL
  obtain ⟨e₁,e₂⟩ := bound_residual hz.size h₂ m
  have hrow := raise_coarse (row_coarse h) ht e₂
  have hcol := zero_oscillation A' hK hC h₀ ht he e₁
  obtain ⟨g,S,hS,hp'',hf⟩ := collapse hp' hrow hcol
  exact ⟨s,h₁,h₂,g,S,fun z h' => ht z (hS z h'),hp'',hf⟩

#print axioms remainder
end Cyclic.Orders.Joint.Scale
end
