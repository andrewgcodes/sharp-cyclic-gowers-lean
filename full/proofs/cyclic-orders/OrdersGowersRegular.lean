import OrdersGowersRegularExtract
import OrdersGowersRegularScale

/-!
# From finite-test regularity and Haar compression to prime cycles

All model-dependent choices occur before the prime is introduced.
Regularity can return any of finitely many stages. Our final list is
the finite union of the quotient tests selected for those stages.
-/
noncomputable section
namespace Cyclic.Orders.Nil.Regular
open Finset
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {s p d D n : ℕ} {δ η ε : ℝ}

open Transfer

theorem prime_transfer (hs : 2 ≤ s) (ht : HaarBound (s-1)) (reg : Regularity s) :
    FinitePrime s := by
  obtain ⟨A,hA,hH⟩ := ht
  obtain ⟨C,hC,hscale⟩ := scale s A hA
  refine ⟨C,hC,?_⟩
  intro n hn
  obtain ⟨hd,hη'⟩ := hscale n hn
  let δ := eps n
  let η := eps (A * index s n)
  let D := A * (index s n)^A
  have hδ : 0 < δ := by unfold δ eps; positivity
  have hη : 0 < η := by unfold η eps; positivity
  have available (S : Stage s) : Available S D δ η :=
    available_of_haar hs (hH (index_ge s n)) S
  let N (S : Stage s) := Classical.choice (make_plan hs hδ hη (available S))
  obtain ⟨T,P,hP⟩ := reg (error s δ η) (error_pos _ hδ hη) (fun S => (N S).req)
  refine ⟨T.biUnion (fun S => (N S).list),P,?_,?_⟩
  · intro t h
    obtain ⟨S,_,ht⟩ := mem_biUnion.mp h
    obtain ⟨h₁,h₂,h₃⟩ := (N S).good ht
    exact ⟨h₁.trans hd,h₂,h₃⟩
  intro p _ hp hm f hf hu
  obtain ⟨S,hS,F,hF,u,hp',hb,e,r,hdec,he,hr⟩ := hP p hp hm f hf
  obtain ⟨t,ht,v,hv,hscore⟩ := (N S).extract hδ hη hf hu hF hp' hb hdec he hr
  exact ⟨t,mem_biUnion.mpr ⟨S,hS,ht⟩,v,hv,hη'.trans hscore⟩

#print axioms base_inequality
#print axioms prime_transfer

end Cyclic.Orders.Nil.Regular
end
