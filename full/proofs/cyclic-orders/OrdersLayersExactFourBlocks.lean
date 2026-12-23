import OrdersLayersExactFourOutput
import OrdersLayersExactFourTaylor

/-! The denominator 6q clears the two rational coefficients before
any approximation modulo one. Each skew contribution involves either
a single small block or a pair of blocks from distinct edges. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Cubic
open Finset
open scoped BigOperators
set_option autoImplicit false
variable {V : Type} [AddCommGroup V] [Module ℝ V] {T : Form V}
  {ε δ x y : ℝ} {M q : ℕ} {small : V → Prop}

lemma Turns.mono (h : Turns δ x) (hδε : δ ≤ ε) : Turns ε x := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,hi.trans hδε⟩

lemma Turns.add (hx : Turns δ x) (hy : Turns ε y) : Turns (δ+ε) (x+y) := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  exact ⟨i+j,by rw [Int.cast_add,add_sub_add_comm]; exact (abs_add_le _ _).trans (add_le_add hi hj)⟩

lemma Turns.sub (hx : Turns δ x) (hy : Turns ε y) : Turns (δ+ε) (x-y) := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  exact ⟨i-j,by rw [Int.cast_sub,sub_sub_sub_comm]; exact (abs_sub _ _).trans (add_le_add hi hj)⟩

lemma Turns.triple (hx : Turns δ x) : Turns (3*δ) (3*x) := by
  convert (hx.add hx).add hx using 1 <;> ring

lemma Turns.sum {m : ℕ} {u : Fin m → ℝ} (h : ∀ i, Turns δ (u i)) :
    Turns (m*δ) (∑ i, u i) := by
  choose a ha using h
  refine ⟨∑ i, a i,?_⟩
  rw [Int.cast_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => ha i)).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma skew_scale (T : Form V) (c : ℝ) (l x z : V) :
    skew T (c • l) x z = c * skew T l x z := by
  simp only [skew,map_smul,LinearMap.smul_apply,smul_eq_mul,mul_sub]

lemma Blocks.left {x : V} (hx : Blocks small M x) (hd : 0 ≤ δ) (l z : V)
    (h : ∀ u, small u → Turns δ ((q:ℝ) * skew T l u z)) :
    Turns (M*δ) ((q:ℝ) * skew T l x z) := by
  obtain ⟨m,hm,u,hu,rfl⟩ := hx
  have hh := (Turns.sum fun i => h (u i) (hu i)).mono
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hd)
  simpa only [skew,map_sum,LinearMap.sum_apply,← sum_sub_distrib,mul_sum] using hh

lemma Blocks.right {x : V} (hx : Blocks small M x) (hd : 0 ≤ δ) (l z : V)
    (h : ∀ u, small u → Turns δ ((q:ℝ) * skew T l z u)) :
    Turns (M*δ) ((q:ℝ) * skew T l z x) := by
  obtain ⟨m,hm,u,hu,rfl⟩ := hx
  have hh := (Turns.sum fun i => h (u i) (hu i)).mono
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hd)
  simpa only [skew,map_sum,← sum_sub_distrib,mul_sum] using hh

def charge (M : ℕ) (δ : ℝ) : ℝ := 3*(M*δ) + M*(M*δ)

theorem correction_bound {a b : V × V} {l : V}
    (ha : Blocks small M a.2) (hb : Blocks small M b.2) (hd : 0 ≤ δ)
    (h : ∀ u, small u → Turns δ ((q:ℝ) * skew T l u b.1))
    (hh : ∀ u, small u → ∀ v, small v → Turns δ ((q:ℝ) * skew T l u v)) :
    Turns (charge M δ) (correction T ((6*(q:ℝ)) • l) a b) := by
  have h₁ := ha.left hd l b.1 h
  have h₂ := ha.left (mul_nonneg (Nat.cast_nonneg _) hd) l b.2
    (fun u hu => hb.right hd l u (hh u hu))
  rw [correction,skew_scale,skew_scale]
  unfold charge
  convert h₁.triple.sub h₂ using 1
  ring

theorem increment_bound {m : ℕ} {T : Tri m} {small : Vec m → Prop}
    {a b : State m} {l : Vec m}
    (symm : ∀ u v w, T u v w = T u w v) (x : State m)
    (ha : Blocks small M a.2) (hb : Blocks small M b.2) (hd : 0 ≤ δ)
    (h : Vary T q δ small l a.1 b.1) :
    Turns (2 * charge M δ)
      (T ((6*(q:ℝ)) • l) a.1 b.1 - increment T ((6*(q:ℝ)) • l) x a b) := by
  have h₁ := correction_bound (a := a) (b := b) ha hb hd
    (fun u hu => (h u hu).2.1) (fun u hu => (h u hu).2.2)
  have h₂ := correction_bound (a := b) (b := a) hb ha hd
    (fun u hu => (h u hu).1) (fun u hu => (h u hu).2.2)
  rw [increment_eq symm,sub_sub_cancel,two_mul]
  exact h₁.add h₂

#print axioms correction_bound
#print axioms increment_bound
end Cyclic.Orders.NearFour.Exact.Cubic
end
