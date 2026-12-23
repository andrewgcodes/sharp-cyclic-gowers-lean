import OrdersSpreadStep

/-! Iterate the fixed-length argument and remove an
ordered error of the entire arity without changing the prescribed
word length. -/
noncomputable section
namespace Cyclic.Orders.Joint.Spread
open Finset Sharp Ordered
open Cube (pr pr_mono)
open Return (Steps turn push join)
open Denom.Exact (ev IBox)
open NearFour.Exact.Spectral (boxBalls)
open Coefficients (panel lines chain)
open scoped Classical BigOperators
set_option autoImplicit false
variable {m r j k s l d e n N J K a b c C : ℕ}



theorem all (h : Captures s N C) (hm : m+r=s+1) : ∃ c, 1 ≤ c ∧ Peel m r N c := by
  induction r generalizing m with
  | zero => exact ⟨_,le_rfl,peel_none m N⟩
  | succ r ih =>
    obtain ⟨c,_,hc⟩ := ih (m:=m+1) (by omega)
    exact advance (by omega) h hc

def Strip (s N c : ℕ) :=
  ∀ {n l d e a J : ℕ}, N ≤ n → 2 ≤ n → l ≤ n^2 → d ≤ n^3 → e ≤ n → a ≤ n →
  ∀ (W : Fin d → ℝ) (P : Shape s l → Prop)
    (F g : Shape s l → ℝ) (A : ℝ → Prop),
    eps n ≤ pr P → lines n ((boxBalls e W).near 1) P F →
    D s n g → Cost a J A → (∀ x, P x → A (F x - g x)) →
    ∃ E, Cost a (c*(J+n^4)) E ∧ eps (c*n) ≤ pr (fun x => P x ∧ E (F x))

theorem strip (h : Captures s N C) : ∃ c, 1 ≤ c ∧ Strip (s+1) N c := by
  obtain ⟨c,hc,hp⟩ := all (m:=0) (r:=s+1) h (by omega)
  refine ⟨c,hc,?_⟩
  intro n l d e a J hN hn hl hd he ha W P F g A hμ hF hg hA hfit
  have pad (Q : Shape (s+1) l → Prop) :
      pr (fun x : Shape 0 l × Shape (s+1) l => Q x.2) = pr Q := by
    rw [Cube.pr_pair (fun _ z => Q z),Law.avg_const]
  obtain ⟨E,hE,hh⟩ := hp hN hn hl hd he ha W (fun _ => P) (fun _ => F)
    (fun _ => g) A (hμ.trans_eq (pad P).symm)
    ⟨fun _ i => Fin.elim0 i,fun _ => hF⟩ (fun _ => hg) hA (fun _ => hfit)
  exact ⟨E,hE,hh.trans_eq (pad (fun x => P x ∧ E (F x)))⟩

#print axioms strip
end Cyclic.Orders.Joint.Spread
end
