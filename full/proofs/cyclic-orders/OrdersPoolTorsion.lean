import OrdersPoolRestrict

/-! One set covers every intersection on the good samples. The
sumset conclusion permits arbitrary repeated elements. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pool
open Finset
open NearFour (convPow pinsker)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {G : Type} [AddCommGroup G]
open Denom.Exact (IBox)
open Cube (pr)

theorem torsion (b : ℕ) (hb : 1 ≤ b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → N ≤ t →
    ∀ {p : ℕ} [Fact (Nat.Prime p)] {G I : Type} [AddCommGroup G] [Fintype I] [Nonempty I]
      {d : ℕ}, (∀ g : G, p • g = 0) → d ≤ A*t^b → ∀ P : I → Fin d → G,
    ∃ S T : Finset G, (T.card:ℝ) ≤ Real.exp (↑(C*t^(2*b+1):ℕ)) ∧
      (∀ x, Inside S (2^(A*t^b)) x → x ∈ T) ∧
      99/100 ≤ pr (fun a : Fin (1+8*b) → I =>
        ∀ v, (∀ i, IBox (A*t^b) (P (a i)) v) → v ∈ S) := by
  obtain ⟨C,N,hC,F⟩ := finite b hb A ha
  refine ⟨C,N,hC,?_⟩
  intro t ht hn p _ G I _ _ _ d hp hd P
  obtain ⟨H,inst,Q,hQ⟩ := finite_range hp P
  obtain ⟨S,T,hT,hs,h⟩ := F t ht hn hd Q
  refine ⟨S.image H.subtype,T.image H.subtype,(Nat.cast_le.mpr card_image_le).trans hT,
    ?_,h.trans (Cube.pr_mono ?_)⟩
  · intro v hv
    obtain ⟨x,hx,hx'⟩ := lift_word H hv
    exact mem_image.mpr ⟨x,hs _ hx',hx⟩
  intro a hh v hv
  choose z hz hb' using fun i => word_in H (hQ (a i)) (hv i)
  let j : Fin (1+8*b) := ⟨0,by omega⟩
  refine mem_image.mpr ⟨z j,hh _ ?_,hz j⟩
  intro i
  have e : z i = z j := Subtype.ext ((hz i).trans (hz j).symm)
  rw [← e]
  exact hb' i

#print axioms torsion
end Cyclic.Orders.Joint.Pool
end
