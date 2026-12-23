import Control
import CoordResolutionGroup

/-!
# The suspended group in translation-first coordinates

Write a group element as (t,q), with q(s) = a + s b + binom(s,2) c,
b of weight at least two, c of weight three. The product evaluates to
q(s+u) r(s). This is the translation-first form of the right quotient
suspension. It uses the original ordered coordinates without a BCH change.
-/
noncomputable section
namespace Cyclic.Control.Period
open Coord Coord.Resolution
set_option autoImplicit false
variable {d n : ℕ} {G : Model d}

def bin (t : ℝ) := t*(t-1)/2

lemma lev_add {x y : Vec d} (hx : G.level n x) (hy : G.level n y) :
    G.level n (x + y) := by
  intro i hi
  simp only [Pi.add_apply,hx i hi,hy i hi,add_zero]

lemma lev_scale {x : Vec d} (hx : G.level n x) (t : ℝ) : G.level n (t • x) := by
  intro i hi
  simp only [Pi.smul_apply,smul_eq_mul,hx i hi,mul_zero]

lemma int_add {x y : Vec d} (hx : integral x) (hy : integral y) :
    integral (x + y) := fun i => IsZ.add (hx i) (hy i)

lemma int_scale {x : Vec d} (hx : integral x) {t : ℝ} (ht : IsZ t) :
    integral (t • x) := fun i => IsZ.mul ht (hx i)

lemma central_err {x : Vec d} (hx : G.level 2 x) (y : Vec d) :
    G.level 3 (err G x y) := by
  rw [err_eq_comm G hx]
  exact G.level_comm hx (G.level_one y)

lemma mul_move (x : Vec d) {h : Vec d} (hh : G.level 2 h) (y : Vec d) :
    G.mul (x + h) y = G.mul x y + (h + err G h y) := by
  have he : G.mul h y = y + (h + err G h y) := by unfold err; abel
  rw [← mul_high G x hh, G.assoc, he, mul_add_high G _ _ (lev_add hh (err_high G h y))]

lemma err_scale {h : Vec d} (hh : G.level 2 h) (s : ℝ) (y : Vec d) :
    err G (s • h) y = s • err G h y := by
  ext i
  rw [cross_high G (err_law G i) (G.degree i) (lev_scale hh s)]
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [cross_high G (err_law G i) (G.degree i) hh, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

lemma err_central {c : Vec d} (hc : G.level 3 c) (x y : Vec d) :
    err G (x + c) y = err G x y := by
  have h0 : err G c y = 0 := by
    ext i
    exact sub_eq_zero.mpr (G.mul_low hc (G.level_one y) i (Nat.lt_succ_of_le (G.degree i)))
  rw [err, mul_move x (G.level_mono (by decide) hc) y, h0]
  unfold err
  abel

@[ext] structure Jet (G : Model d) where
  t : ℝ
  a : Vec d
  b : Vec d
  c : Vec d
  hb : G.level 2 b
  hc : G.level 3 c

namespace Jet
variable (p q r : Jet G)

def value (s : ℝ) := p.a + s • p.b + bin s • p.c

lemma value_zero : p.value 0 = p.a := by simp [value,bin]
lemma value_one : p.value 1 = p.a + p.b := by simp [value,bin]

lemma value_two : p.value 2 = p.a + 2 • p.b + p.c := by
  norm_num [value,bin,two_smul]

lemma ext_value {p q : Jet G} (ht : p.t = q.t) (he : ∀ s, p.value s = q.value s) :
    p = q := by
  have ha : p.a = q.a := by simpa only [value_zero] using he 0
  have hb : p.b = q.b := by simpa only [value_one,ha,add_right_inj] using he 1
  have hc : p.c = q.c := by simpa only [value_two,ha,hb,add_right_inj] using he 2
  exact Jet.ext ht ha hb hc

def op : Jet G where
  t := p.t + q.t
  a := G.mul p.a q.a + q.t • (p.b + err G p.b q.a) + bin q.t • p.c
  b := p.b + q.b + q.t • p.c + err G p.b q.a
  c := p.c + q.c
  hb := lev_add (lev_add (lev_add p.hb q.hb) (lev_scale (G.level_mono (by decide) p.hc) _))
    (err_high G _ _)
  hc := lev_add p.hc q.hc

lemma op_value (s : ℝ) : (p.op q).value s = G.mul (p.value (s+q.t)) (q.value s) := by
  have et (u : Jet G) (x : ℝ) :
      u.value x = u.a + (x • u.b + bin x • u.c) := add_assoc _ _ _
  have ht (u : Jet G) (x : ℝ) : G.level 2 (x • u.b + bin x • u.c) :=
    lev_add (lev_scale u.hb x) (lev_scale (G.level_mono (by decide) u.hc) _)
  rw [et p,et q,mul_add_high G _ _ (ht q s),mul_move p.a (ht p (s+q.t)),
    err_central (lev_scale p.hc _) _ _,err_scale p.hb]
  ext i
  simp only [value,op,Pi.add_apply,Pi.smul_apply,smul_eq_mul,bin]
  ring

lemma assoc : (p.op q).op r = p.op (q.op r) := by
  apply ext_value
  · exact add_assoc _ _ _
  intro s
  simp only [op_value,G.assoc]
  have h : s + r.t + q.t = s + (q.op r).t := by change _ = s + (q.t+r.t); ring
  rw [h]

structure Integer (p : Jet G) : Prop where
  t : IsZ p.t
  a : integral p.a
  b : integral p.b
  c : integral p.c

lemma integer_iff : p.Integer ↔ IsZ p.t ∧ integral (p.value 0) ∧
    integral (p.value 1) ∧ integral (p.value 2) := by
  rw [value_zero,value_one,value_two,two_smul]
  constructor
  · intro h
    exact ⟨h.t,h.a,int_add h.a h.b,int_add (int_add h.a (int_add h.b h.b)) h.c⟩
  rintro ⟨ht,ha,hab,habc⟩
  have hb : integral p.b := by simpa using hab.sub ha
  have hc : integral p.c := by simpa using habc.sub (int_add ha (int_add hb hb))
  exact ⟨ht,ha,hb,hc⟩

lemma Integer.value {p : Jet G} (hp : p.Integer) {s : ℝ} (hs : IsZ s) :
    integral (p.value s) :=
  int_add (int_add hp.a (int_scale hp.b hs)) (int_scale hp.c hs.binom)

lemma Integer.op {p q : Jet G} (hp : p.Integer) (hq : q.Integer) : (p.op q).Integer := by
  have he : integral (err G p.b q.a) :=
    (G.mul_integral hp.b hq.a).sub (int_add hp.b hq.a)
  exact ⟨hp.t.add hq.t, int_add (int_add (G.mul_integral hp.a hq.a)
      (int_scale (int_add hp.b he) hq.t)) (int_scale hp.c hq.t.binom),
    int_add (int_add (int_add hp.b hq.b) (int_scale hp.c hq.t)) he,
    int_add hp.c hq.c⟩

end Jet

#print axioms Jet.op_value
#print axioms Jet.assoc
#print axioms Jet.Integer.op
end Cyclic.Control.Period
