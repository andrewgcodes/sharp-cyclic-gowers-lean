import OrdersPlaneSlice

/-! Save the trimmed triple domain and perform the two
restrictions. Every dense result on the final pair set can
then be lifted back to a comparable triple set. -/
noncomputable section
namespace Cyclic.Orders.Joint.Plane
open Finset
open Cube (pr)
open NearFour.Metric (Close)
open NearFour.ShortGrid (Coeff)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H E G : Type} [Fintype H] [Nonempty H] [NormedAddCommGroup E] [AddCommGroup G]
    {π : E →+ G} {r n m v a b c d : ℕ} {f : H → H → G}
    {x u : H → Coeff r} {D : H × H × H → Prop}

theorem extract (h₁ : Fits π a m (v+1) x u f D)
    (h₂ : Fits π b m (12307*a) x u (Function.swap f) (D ∘ trade H))
    (S : H × H × H → Prop) (hs : ∀ z, S z → D z) (hp : eps v ≤ pr S) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2^(12305*a + 12305*b) ∧
    ∃ P : H × H → Prop, (∀ s t, P (s,t) → has S (v+1) s t) ∧
      eps (12307*b) ≤ pr P ∧
      fit π (12305*a+12305*b+m) x u (fun s t => q • f s t) P := by
  obtain ⟨q,hq,hq',T,ht,hT,hl⟩ :=
    both h₁ h₂ (fun z => has S (v+1) z.2.1 z.1 ∧ S z) (fun _ hz => hs _ hz.2) (trim hp)
  obtain ⟨z,P,hP,hp',hf⟩ := slice hT hl
  exact ⟨q,hq,hq',P,fun s t he => (ht _ (hP s t he)).1,hp',hf⟩

#print axioms extract
end Cyclic.Orders.Joint.Plane
end
