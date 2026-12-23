import U3NetworkCost

/-! One dyadic choice simultaneously makes the next entropy increment
small and controls entropy at the longer Fourier moment. -/

noncomputable section
open Finset
open scoped Classical Pointwise ComplexConjugate
namespace Cyclic.U3Network
open Cube (len)
set_option autoImplicit false

variable {G : Type} [Fintype G] [AddCommGroup G] {A : Finset G} {X Y : Law G}
variable {a n l k : ℕ}

def scale (a : ℕ) := 1073741824 * (a+1)
def loss (a : ℕ) := 4000*a + 4
def width (a : ℕ) := (2*(scale a+10))^2 + 1

lemma powers (k : ℕ) : ((2^k:ℕ)^2)^2 = 16^k := by
  rw [← pow_mul,← pow_mul,mul_comm k (2*2),pow_mul]
  rfl

lemma choose_time (a : ℕ) (hn : 2 ≤ n) :
    ∃ k t : ℕ, 2 ≤ t ∧ t^2 = 16^k ∧ t+1 ≤ width a * n^2 ∧
      (t:ℝ) = ((2:ℝ)^k)^2 ∧
      1073741824 * ((a*n:ℕ):ℝ) ≤ (2:ℝ)^k := by
  obtain ⟨k,h₁,h₂⟩ := Mix.dyad (scale a*n)
  have hl : scale a*n + 10 ≤ 2^k := by exact_mod_cast h₁
  have hu : 2^k ≤ 2*(scale a*n+10) := by exact_mod_cast h₂
  have ht : 2 ≤ (2^k:ℕ)^2 := (show 2 ≤ (2:ℕ)^2 by decide).trans
    (Nat.pow_le_pow_left (by omega) 2)
  refine ⟨k,(2^k)^2,ht,powers _,?_,by push_cast; rfl,?_⟩
  · have h₃ : 2^k ≤ 2*(scale a+10)*n := hu.trans (by nlinarith)
    have h₄ : 1 ≤ n^2 := one_le_pow₀ (by omega)
    unfold width
    rw [add_mul,one_mul,← mul_pow]
    exact Nat.add_le_add (Nat.pow_le_pow_left h₃ 2) h₄
  · have h₃ : 1073741824 * (a*n) ≤ 2^k := by
      apply le_trans _ hl
      unfold scale
      nlinarith
    exact_mod_cast h₃

lemma Minimal.selection_time (h : Minimal A X Y) (ha : A.Nonempty)
    (hd : len (A+A) ≤ (2:ℝ)^(a*n)*len A) (hn : 2 ≤ n) :
    ∃ t : ℕ, 2 ≤ t ∧ t+1 ≤ width a * n^2 ∧
      2*(copies X t).cost X ≤ (1/512:ℝ)^2 ∧
      ((copies X (t*t)).conv (uniform A ha)).H ≤ Real.log (len A) + (t:ℝ)*Real.log 2 := by
  obtain ⟨k,t,ht,he,hu,hr,hk⟩ := choose_time a hn
  have hk' : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have h₁ : t+1 ≤ 16^k := by rw [← he]; nlinarith
  have h₂ : t*t = 16^k := by rw [← sq,he]
  have h₃ : 1 ≤ t*t := by nlinarith
  have ht' : (0:ℝ) < t := Nat.cast_pos.mpr (by omega)
  have h₄ : (2:ℝ)^k * (2000 * ((a*n:ℕ):ℝ)) ≤ t/524288 := by
    have h' := mul_le_mul_of_nonneg_left hk (show 0 ≤ (2:ℝ)^k by positivity)
    rw [hr]
    linarith [sq_nonneg ((2:ℝ)^k)]
  refine ⟨t,ht,hu,?_,?_⟩
  · have h' := (copies_cost X t).trans (h.upper ha hd (by omega) h₁)
    have h'' := mul_le_mul_of_nonneg_left log_bounds.2
      (show 0 ≤ (2:ℝ)^k * (2000 * ((a*n:ℕ):ℝ)) by positivity)
    apply le_of_mul_le_mul_left _ ht'
    linarith
  · have h' := copies_plus X (uniform A ha) h₃
    have h'' := h.upper ha hd h₃ h₂.le
    have hsm : ((a*n:ℕ):ℝ) + (2:ℝ)^k * (2000 * ((a*n:ℕ):ℝ)) ≤ t := by
      have h₅ := mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg (a*n) : 0 ≤ ((a*n:ℕ):ℝ))
      linarith
    have h₅ := mul_le_mul_of_nonneg_right hsm (log_bounds.1.trans' (by norm_num))
    linarith only [h',h'',h₅,On.sum_H ha hd h.1 (uniform_on ha)]

lemma Minimal.size_bound (h : Minimal A X Y) (ha : A.Nonempty)
    (hd : len (A+A) ≤ (2:ℝ)^(a*n)*len A) (hn : 2 ≤ n) {R : G → Prop}
    (hr : 1/2 ≤ X.probability R) :
    ∃ S ⊆ A, len A / (2:ℝ)^(loss a * n) ≤ len S ∧ ∀ x ∈ S, R x := by
  obtain ⟨S,hS,hs,hR⟩ := h.1.transfer ha hr
  refine ⟨S,hS,le_trans ?_ hs,hR⟩
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (Cube.len_nonneg _)
  rw [← Real.exp_log (show 0 < (2:ℝ)^(loss a*n) by positivity),← Real.exp_neg,
    Real.exp_le_exp,Real.log_pow]
  have h₁ := (h.start ha hd).2
  have h₂ : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ Real.log 2 by linarith [log_bounds.1])
  unfold loss
  push_cast at h₁ ⊢
  linarith [log_bounds.1]

theorem select_law (hn : 2 ≤ n) (ha : A.Nonempty)
    (hd : len (A+A) ≤ (2:ℝ)^(a*n)*len A) :
    ∃ (X : Law G) (t : ℕ) (S : Finset G), 2 ≤ t ∧ t+1 ≤ width a * n^2 ∧
      S ⊆ A ∧ len A / (2:ℝ)^(loss a * n) ≤ len S ∧
      (∀ x ∈ S, ∀ y ∈ S, ∑ z, |(translate (copies X t) x).mass z -
        (translate (copies X t) y).mass z| ≤ (1:ℝ)/64) ∧
      ((copies X (t*t)).conv (uniform A ha)).H ≤ Real.log (len A) + (t:ℝ)*Real.log 2 := by
  obtain ⟨X,Y,h⟩ := minimize ha
  obtain ⟨t,ht,hu,hc,he⟩ := h.selection_time ha hd hn
  obtain ⟨R,hr,_,hcl⟩ := selected _ _ hc
  obtain ⟨S,hS,hs,hR⟩ := h.size_bound ha hd hn hr
  exact ⟨X,t,S,ht,hu,hS,hs,fun x hx y hy => hcl x y (hR _ hx) (hR _ hy),he⟩

#print axioms select_law

end Cyclic.U3Network
end
