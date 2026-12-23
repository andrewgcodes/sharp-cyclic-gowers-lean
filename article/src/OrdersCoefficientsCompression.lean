import OrdersCoefficientsCapture
import OrdersOrderedExtend

/-! Compress one variable using bounded words. The number of symbols of
its values enters the word length alone. The columns used as differences
are expanded back to the actual two labels. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Denom.Exact Counting
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {n m t k d b : ℕ}

lemma bounds (B : Balls V) : Ordered.Bounds B.near :=
  ⟨B.zero,fun h l => B.mono l h,B.triangle,B.minus⟩

def spanList (P : Fin d → V) (x : V) (T : Finset V) :=
  Fin.append P (Fin.append (fun _ : Fin 1 => x) (enum T))

lemma spans_near {P : Fin d → V} {x y : V} {T : Finset V} {B : Balls V}
    (h : (combined B t b P).spans T k (x-y)) :
    Thick B (k*t) (RBox ((b+1)*k+1) (spanList P y T)) x := by
  obtain ⟨A,hA,C,hC,h⟩ := h
  obtain ⟨z,hz,he⟩ := from_combined h
  have hr := hz.append ((IBox.one y 1).append ((total_box hA).sub (total_box hC)))
  refine ⟨_,hr,?_⟩
  convert he using 1
  abel

lemma signed_pair (x y : V) :
    IBox 0 (Fin.append (fun _ : Fin 1 => x) (fun _ : Fin 1 => y)) (x-y) := by
  have h : IBox 0 (fun _ : Fin 1 => y) (-y) :=
    ⟨fun _ => -1,by simp,by simp [ev]⟩
  rw [sub_eq_add_neg]
  exact (IBox.one x 0).append h

omit [Fintype H] [AddCommGroup H] in
lemma span_sources {P : Fin d → V} {x : H} {S : H → Prop} {f : H → V} {T : Finset V}
    (hx : S x) (ht : ∀ z ∈ T, ∃ y, S y ∧ f y - f x = z) :
    ∃ W : Fin (d+(1+T.card)) → Fin 2 → V, (∀ i j, source S f P (W i j)) ∧
      ∀ i, IBox 0 (W i) (spanList P (f x) T i) := by
  have aux (i) : ∃ W : Fin 2 → V, (∀ j, source S f P (W j)) ∧
      IBox 0 W (spanList P (f x) T i) := by
    unfold spanList
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact ⟨_,fun _ => Or.inr ⟨i,rfl⟩,singleton_signed _ (by decide)⟩
    | right i =>
      rw [Fin.append_right]
      induction i using Fin.addCases with
      | left i =>
        rw [Fin.append_left]
        exact ⟨_,fun _ => Or.inl ⟨x,hx,rfl⟩,singleton_signed _ (by decide)⟩
      | right i =>
        rw [Fin.append_right]
        obtain ⟨y,hy,he⟩ := ht (enum T i) (T.equivFin.symm i).property
        rw [← he]
        exact ⟨_,source_append (U := fun _ : Fin 1 => f y) (W := fun _ : Fin 1 => f x)
          (fun _ => Or.inl ⟨y,hy,rfl⟩) (fun _ => Or.inl ⟨x,hx,rfl⟩),signed_pair _ _⟩
  choose W hw he using aux
  exact ⟨W,hw,he⟩

namespace Single
def loss := 72077*8
def lenBound (m : ℕ) := (2*m)^208000
def steps (m : ℕ) := 16*lenBound m*(8*m)
def budget (m : ℕ) := (m+(1+lenBound m))*2 + ((m+1)*steps m+1) + steps m

lemma growth : Growth budget := by
  have h := Growth.base
  have one := Growth.const 1
  have l : Growth lenBound := ((Growth.const 2).mul h).pow 208000
  have s : Growth steps := ((Growth.const 16).mul l).mul ((Growth.const 8).mul h)
  exact ((((h.add (one.add l)).mul (Growth.const 2)).add
    (((h.add one).mul s).add one))).add s

lemma compress {A : H → Prop} {f : H → V} (B : Balls V) (hn : 2 ≤ n) (hm : n ≤ m)
    (hsym : symbols A f ≤ 2^m) (h : eps (8*n) ≤ pr (quad (B.near 1) A f)) :
    ∃ (S : H → Prop) (x : H) (T : Finset V),
      (∀ i, S i → A i) ∧ eps (loss*n) ≤ pr S ∧ S x ∧ T.card ≤ lenBound m ∧
      (∀ z ∈ T, ∃ i, S i ∧ f i - f x = z) ∧
      ∀ i, S i → B.spans T (steps m) (f i - f x) := by
  let K := (2:ℝ)^(2*n)
  have hk : 2 ≤ K := le_self_pow₀ (by norm_num) (by omega)
  have hk' : 2 ≤ K^4 := hk.trans (le_self_pow₀ (by linarith) (by decide))
  have hk4 : K^4 = 2^(8*n) := by rw [show K = 2^(2*n) from rfl,← pow_mul]; congr 1; omega
  have he : size H^3/K^4 ≤ num (((bounds B).balls (8*n)).inQuad A f) := by
    rw [hk4,← inv_mul_eq_div,← one_div]
    apply (bounds B).episodes
    exact h.trans (Cube.pr_mono fun _ hx =>
      ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1,B.mono (by omega) hx.2.2.2.2⟩)
  obtain ⟨S,x,T,Q,hS,hpr,hx,hQ,hT,hz,hspan⟩ :=
    metric_differences _ A f (K^4) hk' he
  have hm' : 2 ≤ 2*m := by omega
  have hl : K ≤ 2^(2*m) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hsy : (symbols A f:ℝ) ≤ 2^(2*m) := by
    exact_mod_cast hsym.trans (Nat.pow_le_pow_right (by decide) (show m ≤ 2*m by omega))
  have hq : Q ≤ lenBound m := Nat.cast_le (α := ℝ) |>.mp
    (hQ.trans (Short.Individual.metric_length hm' hk hl (symbols_pos f (hS _ hx)) hsy))
  refine ⟨S,x,T,hS,?_,hx,hT.trans hq,?_,?_⟩
  · rw [Cube.le_pr]
    rw [Real.exp_neg,show (72077:ℝ) = (↑(72077:ℕ):ℝ) by norm_num,Real.exp_nat_mul,
      Real.exp_log (by positivity : 0 < K^4),hk4,← pow_mul] at hpr
    rw [eps,one_div,loss,mul_assoc,Nat.mul_comm 72077]
    exact hpr
  · intro z hz'
    exact hz z hz'
  · intro i hi
    obtain ⟨D,hD,E,hE,hf⟩ := hspan i hi
    exact ⟨D,hD,E,hE,B.mono (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq)
      (Nat.mul_le_mul_left _ hm)) hf⟩

#print axioms compress
end Single
end Cyclic.Orders.Coefficients
end
