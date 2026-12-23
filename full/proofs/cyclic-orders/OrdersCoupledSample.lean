import OrdersCoupledBounds

/-! Choose the separation alphabet only after the original
scale has been fixed. Counting at one fifth of that scale pays
for the rank and the full coefficient count. -/
noncomputable section
namespace Cyclic.Orders.Joint.Coupled
open Finset Function
open NearFour.Exact
open NearFour.Anchor (read read_apply input Z realZ realZ_bound)
open NearFour.Metric (Close)
open NearFour (Vec)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] {S : Set G} {m r K p : ℕ}
variable {π : Vec r →+ G} {u : Fin m → G} {H : ℝ}
open Smoothed (patch Covers near)
open NearFour.Extract (eventually_small)
open Denom.Exact (IBox ev)
variable {k R t n D A B C b d e : ℕ}

section
def overhead (A C : ℕ) := 90*C+10*(1+A)

lemma charge (hn : 30 ≤ n) (hk : k ≤ 2*(C*n*R)) :
    2^(3*(C*n*R)+3*k) ≤ ((2:ℕ)^(n/5))^(90*C*R) := by
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc _ ≤ 9*(C*n*R) := by omega
       _ ≤ 9*(C*(10*(n/5))*R) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (by omega)))
       _ = _ := by ring

theorem compress_dyadic {v : Fin k → G} (hn : 30 ≤ n)
    (hr : r ≤ 2^(A*n)) (hR : 90*C*R+1 ≤ (2^(n/5))^3)
    (hk : k ≤ 2*(C*n*R)) (hk' : k ≤ 2^n)
    (hd : (2^n)^k ≤ 2^(3*(C*n*R))*(patch π (2^(C*n)) v (2^n)).card) :
    ∃ m ≤ overhead A C * R, ∃ (u : Fin m → G) (D : ℕ), 1 ≤ D ∧ D ≤ 2^n ∧
      (∀ i, u i ∈ sums (2^(n/5)) (seed v)) ∧ ∀ x, Covers π (2^(C*n)) v x →
        ScaledPair.NearBox π (2^(overhead A C*n)) u (overhead A C*n) (D • x) := by
  obtain ⟨hp,hM,_⟩ := smaller_scale hn
  obtain ⟨m,hm,u,D,hD,hD',hu,hx⟩ := compress hM hp hR (by positivity) hd (charge hn hk)
  let B := 2^((1+A)*n)
  have hn' : 2^n ≤ B := Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by omega))
  have hB : 2 ≤ B := (Nat.le_self_pow (by omega) _).trans hn'
  have hq : D ≤ 2^n := hD'.trans ((Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 5)).trans hM)
  have hℓ : m ≤ 2^n := hm.trans ((Nat.le_of_lt hR).trans
    ((Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 5)).trans hM))
  have hsmall : 2^(n/5) ≤ B := (Nat.pow_le_pow_right (by decide) (Nat.div_le_self n 5)).trans hn'
  have hbig : r ≤ B := hr.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right n (by omega)))
  obtain ⟨hw,hy⟩ := expenses hB (hk'.trans hn') (hq.trans hn') hsmall (hℓ.trans hn') hbig
  have hh : B^10*2^(C*n) ≤ 2^(overhead A C*n) := by
    unfold B overhead
    rw [← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [add_mul (90*C),mul_assoc 10,mul_comm _ 10,mul_assoc 90]
    omega
  refine ⟨m,hm.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)),u,D,hD,hq,hu,?_⟩
  intro x hv
  obtain ⟨z,hz,he⟩ := hx x hv
  refine ⟨read u z,⟨z,fun i => (hz i).trans (hw.trans ((Nat.le_mul_of_pos_right _
    (show 1 ≤ (2:ℕ)^(C*n) from Nat.one_le_two_pow)).trans hh)),read_apply ..⟩,he.mono ?_⟩
  have := (Nat.mul_le_mul_right (2^(C*n)) hy).trans hh
  exact_mod_cast this

#print axioms compress_dyadic
end

/-! Combine the short generating theorem and the
uniform count of near-relations for a finite sample. -/
section
theorem sample (b A : ℕ) (hb : 1 ≤ b) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ {n t : ℕ}, N ≤ n → 2 ≤ t → t ≤ n → n ≤ t^b →
    ∀ {G I α : Type} [AddCommGroup G] [Fintype I] [Nonempty I] [Fintype α] {r d e : ℕ},
      r ≤ 2^(A*n) → d ≤ A*n^3 → e ≤ A*n^4 →
    ∀ (π : Vec r →+ G) (P : I → Fin d → G) (W : Fin e → G) (X : α → G),
    ∃ m ≤ C*(1+e+d*t), ∃ (u : Fin m → G) (D : ℕ), 1 ≤ D ∧ D ≤ 2^n ∧
      99/100 ≤ Cube.pr (fun a : Fin (8*b+1) → I => ∀ i,
        (∀ j, near π (P (a j)) W (2^(A*n)) (2^(A*n)) (X i)) →
        ScaledPair.NearBox π (2^(C*n)) u (C*n) (D • X i)) := by
  obtain ⟨C,N,hC,h⟩ := Smoothed.list_bound b A hb
  obtain ⟨N',hN'⟩ := threshold A C
  refine ⟨overhead A C,max N N',by unfold overhead;omega,?_⟩
  intro n t hn ht htn hnt G I α _ _ _ _ r d e hr hd he π P W X
  obtain ⟨hp,hb',hR⟩ := hN' (by omega) htn hd he
  obtain ⟨k,v,hk,_,hsize,hs⟩ := h (by omega) ht htn hnt hr hd he π P W X
  obtain ⟨m,hm,u,D,hD,hD',_,hu⟩ := compress_dyadic hp hr hR hk (hk.trans hb') hsize
  exact ⟨m,hm,u,D,hD,hD',hs.trans (Cube.pr_mono fun a ha i hi => hu _ (ha i hi))⟩

#print axioms sample
end

end Cyclic.Orders.Joint.Coupled
end
