import OrdersControlNewton

/-! A group difference of a weighted polynomial curve has degree one
lower in every coordinate. This also yields closure of the lower-degree
curves under pointwise products. -/
noncomputable section
namespace Cyclic.Orders.Nil.Period
set_option autoImplicit false
variable {d k : ℕ} {G : Model d} {p q r : ℝ → Vec d}

def Regular (G : Model d) (p : ℝ → Vec d) : Prop :=
  ∀ i, uni.deg (G.w i) (fun t => p t i)

def Lower (G : Model d) (p : ℝ → Vec d) : Prop :=
  ∀ i, uni.deg (G.w i - 1) (fun t => p t i)

lemma Regular.mul (hp : Regular G p) (hq : Regular G q) :
    Regular G (fun t => G.mul (p t) (q t)) :=
  PolynomialOps.prod uni (G := G) (p := p) (q := q) hp hq

lemma Regular.inv (hp : Regular G p) : Regular G (fun t => G.inv (p t)) :=
  PolynomialOps.inv uni (G := G) (p := p) hp

lemma Regular.shift (hp : Regular G p) (s : ℝ) : Regular G (fun t => p (t+s)) :=
  fun i => degree_shift (hp i) s

lemma Lower.regular (hp : Lower G p) : Regular G p :=
  fun i => uni.mono (Nat.sub_le _ _) (hp i)

lemma Lower.shift (hp : Lower G p) (s : ℝ) : Lower G (fun t => p (t+s)) :=
  fun i => degree_shift (hp i) s

lemma change_degree {f} (hf : Cross G.w k f) (hp : Regular G p) (hq : Regular G q)
    (hr : Regular G r) (hd : Lower G (fun t => p t - r t)) :
    uni.deg (k-1) (fun t => f (p t) (q t) - f (r t) (q t)) := by
  induction hf with
  | zero => simp only [sub_zero];exact uni.const _
  | pair i j =>
    simp only [← sub_mul]
    exact uni.mono (by have := G.positive i;omega) (uni.mul (hd i) (hq j))
  | @left l g i hg ih =>
    by_cases hl : l = 0
    · have hz (x y : Vec d) : g x y = 0 :=
        G.cross_vanish hg (G.level_one x) (G.level_one y) (by omega)
      simp only [hz,mul_zero,sub_zero]
      exact uni.const _
    have h₁ := uni.mul (hd i) (PolynomialOps.cross uni (G := G) (p := p) (q := q) hg hp hq)
    have h₂ := uni.mul (hr i) ih
    have he := uni.add (uni.mono (show G.w i-1+l ≤ G.w i+l-1 by
      have := G.positive i;omega) h₁) (uni.mono (by omega) h₂)
    convert he using 1
    funext t
    simp only [Pi.sub_apply];ring
  | @right l g i hg ih =>
    by_cases hl : l = 0
    · have hz (x y : Vec d) : g x y = 0 :=
        G.cross_vanish hg (G.level_one x) (G.level_one y) (by omega)
      simp only [hz,mul_zero,sub_zero]
      exact uni.const _
    simp only [← mul_sub]
    exact uni.mono (by omega) (uni.mul (hq i) ih)
  | scale a _ ih =>
    simp only [← mul_sub]
    exact uni.scale _ ih
  | add _ _ ih ig =>
    simp only [add_sub_add_comm]
    exact uni.add ih ig
  | mono h _ ih => exact uni.mono (Nat.sub_le_sub_right h 1) ih

lemma Lower.mul (hp : Lower G p) (hq : Lower G q) : Lower G (fun t => G.mul (p t) (q t)) := by
  intro i
  have h := change_degree (G.law i) hp.regular hq.regular
    (r := fun _ => 0) (fun _ => uni.const _) (by simpa using hp : Lower G (fun t => p t - 0))
  simpa using uni.add h (uni.add (hp i) (hq i))

def difference (G : Model d) (p : ℝ → Vec d) (s t : ℝ) := G.mul (p (t+s)) (G.inv (p t))

theorem Regular.difference_deg (hp : Regular G p) (s : ℝ) : Lower G (difference G p s) := by
  have hd : Lower G (fun t => p (t+s) - p t) := by
    intro i
    have he : G.w i - 1 + 1 = G.w i := Nat.sub_add_cancel (G.positive i)
    exact degree_diff (k := G.w i - 1) (f := fun t => p t i)
      (by rw [he];exact hp i) s
  intro i
  have h := uni.add (hd i) (change_degree (G.law i) (hp.shift s) hp.inv hp hd)
  convert h using 1
  funext t
  simp only [difference,Model.mul_inv,Pi.zero_apply,Pi.sub_apply]
  ring

lemma stretch {g : ℤ → Vec d} (hg : G.Curve g) (N m : ℕ) :
    ∃ p, Regular G p ∧ ∀ s : ℝ, ∀ z : ℤ, (N:ℝ)*s + m = z → p s = g z := by
  unfold Model.Curve at hg
  choose P hP e using hg
  refine ⟨fun s i => (P i).eval (N*s+m),fun i => ?_,?_⟩
  · exact uni.eval (uni.add (uni.scale (N:ℝ) uni_id) (uni.const (m:ℝ))) _ (hP i)
  intro s z hz
  funext i
  simp only [hz,e]

#print axioms Lower.mul
#print axioms Regular.difference_deg
#print axioms stretch
end Cyclic.Orders.Nil.Period
