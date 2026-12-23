import OrdersRectNearFourSix

/-! The comparison reference for the frozen shifts is a single base
triple. It is independent of the reference map used at each total. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Three
open Drop (Trio total move)
open Denom.Exact Formal
set_option autoImplicit false

variable {p r n l e d u v m : ℕ} [Fact (Nat.Prime p)]
  {F : ZMod p → ZMod p → ℝ} {Y : ZMod p → Vec r}
  (P : Palette u F) (D : Private v F) (S : FirstTest n (2*l) e d F Y)

def Live (a h : ZMod p) (i : Formal (ZMod p)) :=
  i.Valid (D.tag (a+h)) ∧ i.Valid (residual P a h)

def Ref (a h : ZMod p) (i : Formal (ZMod p)) :=
  i.Valid (S.tag a) ∧ i.Valid (S.tag (a+h)) ∧ i.Valid (residual P a h)

def Shared (x : Trio (ZMod p)) (s : ZMod p × ZMod p) (i : Formal (ZMod p)) :=
  Ref P S x.1 s.1 i ∧ Ref P S x.2.1 s.2 i ∧ Ref P S x.2.2 (-(s.1+s.2)) i ∧
  i.Valid (triple F x - triple F (move x s))

lemma enforce_live (a h : ZMod p) : Enforce (v+u) (Live P D a h) :=
  (Small.enforce (f := D.tag (a+h)) (D.small _)).and
    (Small.enforce (f := residual P a h) (P.small a h))

lemma enforce_ref (a h : ZMod p) : Enforce (n+(n+u)) (Ref P S a h) :=
  (labels (S.tag a)).and ((labels (S.tag (a+h))).and
    (Small.enforce (f := residual P a h) (P.small a h)))

lemma enforce_shared (hu : u ≤ n) {x : Trio (ZMod p)} {s : ZMod p × ZMod p}
    (hc : color P x = color P (move x s)) :
    Enforce (13*n) (Shared P S x s) := by
  have h := (triple_small P hc (Drop.move_total x s).symm).enforce
  exact ((enforce_ref P S x.1 s.1).and ((enforce_ref P S x.2.1 s.2).and
    ((enforce_ref P S x.2.2 (-(s.1+s.2))).and h))).mono (by omega)

def tagCost (m n : ℕ) := n + (15*n)*m

lemma make_tag (hu : u ≤ n) (hv : v ≤ n) {x : Trio (ZMod p)}
    {s : Fin m → ZMod p × ZMod p}
    (hc : ∀ i, color P x = color P (move x (s i)))
    (f : ZMod p × ZMod p → ZMod p) :
    ∃ tag : ZMod p → ZMod p → Labels (tagCost m n), ∀ a (w : Formal (ZMod p)),
      w.Valid (tag a) → w.Valid (S.tag a) ∧ ∀ i, Live P D a (f (s i)) w ∧ Shared P S x (s i) w := by
  have h (a : ZMod p) : Enforce (tagCost m n) (fun w =>
      w.Valid (S.tag a) ∧ ∀ i, Live P D a (f (s i)) w ∧ Shared P S x (s i) w) := by
    refine (labels (S.tag a)).and (together (n := 15*n) ?_)
    intro i
    exact ((enforce_live P D a (f (s i))).and (enforce_shared P S hu (hc i))).mono (by omega)
  unfold Enforce at h
  choose tag ht using h
  exact ⟨tag,ht⟩

def delta (F : ZMod p → ZMod p → ℝ) (a h : ZMod p) := F a - F (a+h)

lemma match_rows {a a₀ h : ZMod p} {i : Formal (ZMod p)}
    (hk : P.key a h = P.key a₀ h)
    (hi : i.Valid (residual P a h)) (h₀ : i.Valid (residual P a₀ h)) :
    i.eval (delta F a h) = i.eval (delta F a₀ h) := by
  have e : delta F a h - delta F a₀ h = residual P a h - residual P a₀ h := by
    unfold delta residual
    rw [hk]
    abel
  rw [←sub_eq_zero,←eval_sub_fun,e,eval_sub_fun,hi.eval_eq_zero _ (fun _ _ h => h),
    h₀.eval_eq_zero _ (fun _ _ h => h),sub_zero]

lemma adjust (hl : 1 ≤ l) {a a₀ h : ZMod p} {i j : Formal (ZMod p)}
    (ha : S.S a₀) (hh : S.S (a₀+h)) (hk : P.key a h = P.key a₀ h)
    (hi : i.Valid (residual P a h)) (h₀ : Ref P S a₀ h i) (h₁ : Ref P S a₀ h j)
    (li : i.length ≤ 2^l) (lj : j.length ≤ 2^l) (he : i.eval Y = j.eval Y) :
    IBox (e+1) S.U (i.eval (delta F a h) - j.eval (delta F a₀ h)) := by
  have hlen : (i-j).length ≤ 2^(2*l) := by
    refine (length_sub _ _).trans ((Nat.add_le_add li lj).trans ?_)
    rw [←mul_two,←pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hz : (i-j).eval Y = 0 := by rw [eval_sub,he,sub_self]
  have hA := S.test _ ha _ (h₀.1.sub h₁.1) hlen hz
  have hB := S.test _ hh _ (h₀.2.1.sub h₁.2.1) hlen hz
  rw [match_rows P hk hi h₀.2.2,←eval_sub,delta,eval_sub_fun]
  exact box_sub hA hB

lemma compare (hl : 1 ≤ l) {x₀ x : Trio (ZMod p)} {s : ZMod p × ZMod p}
    (ha : S.S x₀.1 ∧ S.S x₀.2.1 ∧ S.S x₀.2.2)
    (hs : S.S (move x₀ s).1 ∧ S.S (move x₀ s).2.1 ∧ S.S (move x₀ s).2.2)
    (hkey : key P s x = key P s x₀) {i j k : Formal (ZMod p)}
    (vi : Live P D x.1 s.1 i ∧ Shared P S x₀ s i)
    (vj : Live P D x.2.1 s.2 j ∧ Shared P S x₀ s j)
    (vk : Live P D x.2.2 (-(s.1+s.2)) k ∧ Shared P S x₀ s k)
    (li : i.length ≤ 2^l) (lj : j.length ≤ 2^l) (lk : k.length ≤ 2^l)
    (ej : j.eval Y = i.eval Y) (ek : k.eval Y = i.eval Y) :
    IBox (e+3) S.U (pay F x i j k - pay F (move x s) i j k) := by
  obtain ⟨ha₁,ha₂,ha₃⟩ := ha
  obtain ⟨hs₁,hs₂,hs₃⟩ := hs
  obtain ⟨hk₁,hk⟩ := Prod.mk.inj hkey
  obtain ⟨hk₂,hk₃⟩ := Prod.mk.inj hk
  have h₁ := adjust P S hl ha₁ hs₁ hk₁ vi.1.2 vi.2.1 vi.2.1 li li rfl
  have h₂ := adjust P S hl ha₂ hs₂ hk₂ vj.1.2 vj.2.2.1 vi.2.2.1 lj li ej
  have h₃ := adjust P S hl ha₃ hs₃ hk₃ vk.1.2 vk.2.2.2.1 vi.2.2.2.1 lk li ek
  have hh := box_add (box_add h₁ h₂) (h₃.mono (Nat.le_succ _))
  have hzero := vi.2.2.2.2.eval_eq_zero _ (fun _ _ h => h)
  have hm : i.eval (delta F x₀.1 s.1) + i.eval (delta F x₀.2.1 s.2) +
      i.eval (delta F x₀.2.2 (-(s.1+s.2))) = 0 := by
    simp only [delta,eval_sub_fun]
    rw [sub_add_sub_comm,sub_add_sub_comm]
    simpa only [triple,move,eval_add_fun,eval_sub_fun] using hzero
  rw [sub_add_sub_comm,sub_add_sub_comm,hm,sub_zero] at hh
  simp only [delta,eval_sub_fun] at hh
  rw [sub_add_sub_comm,sub_add_sub_comm] at hh
  exact hh

#print axioms make_tag
#print axioms compare
end Cyclic.Orders.NearFour.Three
end
