import OrdersLowerNearFourDensity
import OrdersAll

/-! Exact sparse agreement on every fixed power of every cyclic
group. Apply the large-prime result at a larger modulus with complete
blocks, then read the selected nil-polynomial along one of those
blocks. This uses no upper bound on the large-prime threshold. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Agreement
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

def AllModuli (k b : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ {N : ℕ} [NeZero N],
    ∀ (A : (Fin b → ZMod N) → Prop) (q : (Fin b → ZMod N) → ℝ),
      eps n ≤ Cube.pr (exactCube (d := k) A q) →
      ∃ (B : (Fin b → ZMod N) → Prop) (f : (Fin b → ZMod N) → ℝ),
        (∀ x, B x → A x) ∧ eps (C*n) ≤ Cube.pr B ∧ NP (k-1) (n^C) f ∧
        ∀ x, B x → q x = f x

namespace Tile

lemma slack {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    n+t ≤ (t+1)*n ∧ (t+1)*n ≤ n^(t+1) := by
  constructor
  · rw [Nat.succ_mul]
    have := Nat.le_mul_of_pos_right t (by omega : 0 < n)
    omega
  rw [pow_succ]
  exact Nat.mul_le_mul_right n (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hn _))

theorem all_of_large {k b : ℕ} (h : SparseReal k 1 b) : AllModuli k b := by
  obtain ⟨c,hc,hlarge⟩ := h
  obtain ⟨d,hd,hdesc⟩ := NP.descend (k-1) b
  let r := loss k b + 1
  let C := r*c*d
  have hr : 0 < r := Nat.succ_pos _
  refine ⟨C,Nat.mul_pos (Nat.mul_pos hr hc) hd,?_⟩
  intro n hn N _ A q hq
  let m := n + loss k b
  have hm : 2 ≤ m := hn.trans (Nat.le_add_right ..)
  obtain ⟨P,hP⟩ := hlarge m hm
  obtain ⟨p,J,hp,hpl,hJ,hlo,hhi⟩ := choose_prime k N P
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let M := p^1
  have hM : M = p := pow_one _
  have hl : N*((k+1)*J) ≤ M := hlo.trans_eq hM.symm
  have hu : M ≤ 2^(k+2)*(J*N) := hM.le.trans hhi
  have hden := lift_density hl hu hq
  obtain ⟨B,f,hB,hpr,hf,hval⟩ :=
    hP hpl (liftSet M ((k+1)*J) A) (q ∘ read N) hden
  obtain ⟨w,hw⟩ := best_block (Nat.mul_pos (Nat.succ_pos _) hJ) hl B
    (fun y hy => (hB y hy).1)
  have hread (x : Power b N) : read N (block M w x) = x := read_block hl w x
  have hx : NP (k-1) ((m^c)^d) (fun x : Power b N => f (block M w x)) := by
    simp only [as_section]
    exact hdesc (hm.trans (Nat.le_self_pow (by omega) _)) (offset N M w) hf
  obtain ⟨ha,hu'⟩ := slack hn (loss k b)
  refine ⟨fun x => B (block M w x),fun x => f (block M w x),?_,
    (eps_le ?_).trans (hpr.trans hw),hx.mono ?_,?_⟩
  · intro x h
    simpa only [hread] using (hB _ h).2
  · have h₁ : c*m ≤ (r*c)*n := (Nat.mul_le_mul_left c ha).trans_eq
      (by change c*(r*n) = _; ring)
    exact h₁.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hd))
  · rw [show C = r*c*d from rfl,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (ha.trans hu') _) _
  · intro x h
    simpa only [Function.comp_apply,hread] using hval _ h

end Tile

theorem sparse_all_moduli (k b : ℕ) (hk : 1 ≤ k) (hb : 1 ≤ b) : AllModuli k b :=
  Tile.all_of_large (Agreement.sparse_real k 1 b hk le_rfl hb)

theorem sparse_all_primes (k a b : ℕ) (hk : 1 ≤ k) (hb : 1 ≤ b) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ {p : ℕ} [Fact (Nat.Prime p)],
      ∀ (A : Domain p a b → Prop) (q : Domain p a b → ℝ),
      eps n ≤ Cube.pr (exactCube (d := k) A q) →
      ∃ (B : Domain p a b → Prop) (f : Domain p a b → ℝ), (∀ x, B x → A x) ∧
        eps (C*n) ≤ Cube.pr B ∧ NP (k-1) (n^C) f ∧ ∀ x, B x → q x = f x := by
  obtain ⟨C,hC,h⟩ := sparse_all_moduli k b hk hb
  exact ⟨C,hC,fun n hn p _ => h n hn (N := p^a)⟩

#print axioms Tile.all_of_large
#print axioms sparse_all_moduli
#print axioms sparse_all_primes
end Cyclic.Orders.NearFour
end
