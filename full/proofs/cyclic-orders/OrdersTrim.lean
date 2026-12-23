import OrdersPeel

/-! Keep every ordered pair of slots in a covered derivative piece.
The loss depends only on the number of slots. -/
noncomputable section
namespace Cyclic.Orders
open Finset Sharp
open scoped Classical
set_option autoImplicit false

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {a n m : ℕ}

def safe {H : Type} [AddCommGroup H] (X : Fin m → Ω → H) (B : H → H → Prop)
    (x : Ω) := ∀ i j, i ≠ j → B (X j x - X i x) (X i x)

lemma spare (a m : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    ((m*m:ℕ):ℝ) * eps ((a+m*m+1)*n) ≤ eps (a*n+1) := by
  have he : a*n+1+m*m ≤ (a+m*m+1)*n := by
    have hh := Nat.le_mul_of_pos_right (m*m) (show 0 < n by omega)
    rw [add_mul,add_mul,one_mul]
    omega
  refine (mul_le_mul_of_nonneg_left (eps_le he) (Nat.cast_nonneg _)).trans ?_
  have h : ((m*m:ℕ):ℝ) ≤ 2^(m*m) := by exact_mod_cast (Nat.lt_two_pow_self (n:=m*m)).le
  rw [eps,eps,pow_add (2:ℝ) (a*n+1),mul_one_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  simpa only [one_mul,mul_comm] using mul_le_mul_of_nonneg_right h
    (show (0:ℝ) ≤ 2^(a*n+1) by positivity)

lemma trim {H : Type} [AddCommGroup H] {X : Fin m → Ω → H} {B : H → H → Prop}
    {E : Ω → Prop} (hn : 2 ≤ n) (h : eps (a*n) ≤ Cube.pr E)
    (he : ∀ i j, i ≠ j →
      Cube.pr (fun x => E x ∧ ¬B (X j x - X i x) (X i x)) ≤ eps ((a+m*m+1)*n)) :
    eps ((a+1)*n) ≤ Cube.pr (fun x => E x ∧ safe X B x) := by
  let miss (t : Fin m × Fin m) (x : Ω) :=
    E x ∧ t.1 ≠ t.2 ∧ ¬B (X t.2 x - X t.1 x) (X t.1 x)
  have hb (t) : Cube.pr (miss t) ≤ eps ((a+m*m+1)*n) := by
    by_cases ht : t.1 = t.2
    · simpa [miss,ht,Cube.pr_num,Counting.num_sum] using (eps_pos ((a+m*m+1)*n)).le
    exact (Cube.pr_mono (fun x (h : miss t x) => ⟨h.1,h.2.2⟩)).trans (he _ _ ht)
  have ha : Cube.pr (fun x => E x ∧ ¬safe X B x) ≤ eps (a*n+1) := by
    have hi := Cube.pr_union_bound hb
    rw [Counting.size,Fintype.card_prod,Fintype.card_fin] at hi
    refine le_trans (Cube.pr_mono ?_) (hi.trans (spare _ _ hn))
    rintro x ⟨hx,hx'⟩
    unfold safe at hx'
    push Not at hx'
    obtain ⟨i,j,hij,hh⟩ := hx'
    exact ⟨(i,j),hx,hij,hh⟩
  apply le_trans _ (Cube.pr_subtract h ha)
  have hx : eps (a*n+1) = eps (a*n)/2 := by rw [eps,eps,pow_succ,div_div]
  apply le_trans (eps_le (show a*n+1 ≤ (a+1)*n by rw [add_mul];omega))
  rw [hx]
  exact le_of_eq (by ring)

#print axioms trim
end Cyclic.Orders
end
