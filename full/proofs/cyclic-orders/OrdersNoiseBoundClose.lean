import OrdersNoisePullSubgroup

/-! Replace the finite alphabet by an actual bound for
the lift of each relation. The homomorphism on the error space
can have arbitrary kernel. -/
noncomputable section
namespace Cyclic.Orders.Joint.Smoothed
open Finset Denom.Exact
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Mask
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I Ω α : Type} [AddCommGroup G]
variable {d e q r n m B M R T k s : ℕ} {J L : ℝ}
open NearFour.Metric (Close)
variable {π : Vec r →+ G} {H : ℝ}


def relations (π : Vec r →+ G) (B M : ℕ) (H J : ℝ) (X : α → G) (S : α → Prop) :=
  ∀ k, 1 ≤ k → k ≤ B → ∀ l : ℕ, 1 ≤ l → l ≤ M →
  ∀ v : Fin k → α, (∀ i, S (v i)) →
  ∀ D : Finset (Fin k → ℤ), 0 ∈ D →
    (∀ w : Fin k → ℤ, (∀ i, (w i).natAbs < l) → Close π H (ev (X ∘ v) w) → w ∈ D) →
      k * Real.log l ≤ J + k*(1/1000) + Real.log D.card

lemma add_letters {F : Ω → Vec r} (hF : ∀ a, ‖F a‖ ≤ H) (a : Fin k → Ω) :
    ‖∑ i, F (a i)‖ ≤ k*H := by
  apply (norm_sum_le _ _).trans
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun i _ => hF (a i))

lemma close_of_collision {F : Ω → Vec r} {v : Fin k → G} {w : Fin k → ℤ}
    (hF : ∀ a, ‖F a‖ ≤ H) (h : collision (π ∘ F) v w) :
    Close π (2*k*H) (ev v w) := by
  obtain ⟨a,b,he⟩ := h
  refine ⟨(∑ i, F (a i)) - ∑ i, F (b i),?_,by rw [map_sub,map_sum,map_sum,he];rfl⟩
  rw [mul_assoc,two_mul]
  exact (norm_sub_le ..).trans (add_le_add (add_letters hF a) (add_letters hF b))

lemma bound {X : α → G} {S : α → Prop} {U : Fin q → Vec r}
    (h : rich B M J (draw (π ∘ U) U (π ∘ axes r) : Code q r T R → G) X S) :
    relations π B M (2*B*↑(R+1)) J X S := by
  rw [show (draw (π ∘ U) U (π ∘ axes r) : Code q r T R → G) =
    π ∘ draw U U (axes r) from funext fun a => map_draw π U U (axes r) a] at h
  intro k hk hk' l hl hl' v hv D h₀ hd
  apply h k hk hk' l hl hl' v hv D h₀
  intro w hw hc
  exact hd w hw ((close_of_collision (amplitude U) hc).mono (by gcongr))

#print axioms bound

end Cyclic.Orders.Joint.Smoothed
end
