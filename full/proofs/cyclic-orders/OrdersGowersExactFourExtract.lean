import OrdersGowersExactFourPacket
import OrdersGowersNearFour

/-! Choose one heavy frequency per retained derivative, then refine
the domain on both axes without changing that choice. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Test
open Finset Gowers Gowers.Glue
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

lemma peaks {p n : ℕ} [NeZero p] (hn : 1 ≤ n) {f : ZMod p → ℝ} (hf : unit f)
    (hu : eps n ≤ U 4 (fun x => (f x:ℂ))) :
    ∃ (D : X p 2 → Prop) (ξ : X p 2 → ZMod p), eps (36*n) ≤ Cube.pr D ∧
      ∀ x, D x → eps (36*n) ≤ freqMass f x (ξ x) := by
  have h : eps (n*16) ≤ ip (S (d:=3) f) (S f) := by
    rw [ip_self,energy,S_sq,eps_pow]
    exact pow_le_pow_left₀ (eps_pos _).le hu 16
  obtain ⟨D,ξ,hD,hξ⟩ := choose_graph (0 : Fin (2+1)) hf (S_unit hf) (eps_pos _) h
  refine ⟨D,ξ,(eps_le (by omega : n*16+2 ≤ 36*n)).trans ?_,fun x hx =>
    (eps_le (by omega : n*16*2+4 ≤ 36*n)).trans (le_trans ?_ (hξ x hx).1)⟩
  · rw [Ordered.eps_add']
    norm_num [eps] at hD ⊢
    linarith
  · rw [Ordered.eps_add',eps_pow,show eps 4 = 1/16 by norm_num [eps]]
    exact le_of_eq (by ring)

theorem select (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n p : ℕ} [Fact (Nat.Prime p)], 2 ≤ n →
      ∀ {f : ZMod p → ℝ}, unit f → eps (A*n) ≤ U 4 (fun x => (f x:ℂ)) →
      ∃ (D : Index p → Prop) (ξ : Index p → ZMod p), eps (C*n) ≤ Cube.pr D ∧
        Separate D (fun a b => ((ξ (a,b)).val:ℝ)/p) ∧
        ∀ x, D x → eps (C*n) ≤ freqMass f ![x.1,x.2] (ξ x) := by
  obtain ⟨c,hc,hs⟩ := spectrum_two (36*A) (by omega)
  refine ⟨c+36*A,by omega,?_⟩
  intro n p _ hn f hf hu
  obtain ⟨D,ξ,hD,hξ⟩ := peaks (Nat.mul_pos hA (by omega)) hf hu
  rw [← Nat.mul_assoc] at hD hξ
  obtain ⟨E,he,hE,hh⟩ := hs hn hf D ξ hD hξ
  refine ⟨E,fun x => ξ ![x.1,x.2],(eps_le (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))).trans
    hE,hh,fun x hx => ?_⟩
  exact (eps_le (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))).trans (hξ _ (he x hx))

lemma dimension {t a b m r : ℕ} (ht : 2 ≤ t) (hm : m ≤ a*t^8) (hr : r ≤ b*t^10) :
    m+r ≤ 2^((a+b+10)*t^8) := by
  have hx : t^8 ≤ t^10 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₁ : t ≤ t^8 := Nat.le_self_pow (by decide) _
  have h₂ : a+b ≤ (a+b)*t^8 := Nat.le_mul_of_pos_right _ (by positivity)
  calc
    m+r ≤ (a+b)*t^10 := by
      rw [Nat.add_mul]
      exact Nat.add_le_add (hm.trans (Nat.mul_le_mul_left _ hx)) hr
    _ ≤ 2^(a+b) * (2^t)^10 :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ ≤ _ := by
      rw [← pow_mul,← pow_add,Nat.add_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms select
end Cyclic.Orders.NearFour.Exact.Test
end
