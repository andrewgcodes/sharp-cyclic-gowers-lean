import ControlPeriodSlots

/-! The shifted-weight law in sorted coordinates. -/
noncomputable section
namespace Cyclic.Control.Period
open Coord
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

def join (x y : Vec (dim G)) := pack ((read G x).op (read G y))

@[simp] lemma read_join (x y : Vec (dim G)) :
    read G (join G x y) = (read G x).op (read G y) := read_pack _

lemma crossA {n : ℕ} {f} (hf : Cross G.w n f) :
    Cross (weight G) n (fun x y => f (read G x).a (read G y).a) := by
  induction hf with
  | zero => exact .zero
  | pair i j =>
    simpa only [weight_key,wt] using! Cross.pair (w := weight G) (key G (.A i)) (key G (.A j))
  | left i _ ih => simpa only [weight_key,wt] using! ih.left (key G (.A i))
  | right i _ ih => simpa only [weight_key,wt] using! ih.right (key G (.A i))
  | scale r _ ih => exact ih.scale r
  | add _ _ ih ig => exact ih.add ig
  | mono h _ ih => exact ih.mono h

lemma crossB {n : ℕ} {f} (hf : Cross G.w n f) (hn : n ≤ 3) :
    Cross (weight G) (n-1) (fun x y => f (read G x).b (read G y).a) := by
  induction hf with
  | zero => exact .zero
  | pair i j =>
    by_cases hi : 2 ≤ G.w i
    · have e : G.w i + G.w j - 1 = G.w i - 1 + G.w j := by omega
      simp only [e,read,dif_pos hi]
      simpa only [weight_key,wt] using!
        Cross.pair (w := weight G) (key G (.B ⟨i,hi⟩)) (key G (.A j))
    simp only [read,dif_neg hi,zero_mul]
    exact .zero
  | @left k g i hg _ | @right k g i hg _ =>
    have h (x y : Vec (dim G)) : g (read G x).b (read G y).a = 0 :=
      G.cross_vanish hg (read G x).hb (G.level_one _) (by have := G.positive i; omega)
    simp only [h,mul_zero]
    exact .zero
  | scale r _ ih => exact (ih hn).scale r
  | add _ _ ih ig => exact (ih hn).add (ig hn)
  | mono h _ ih => exact (ih (h.trans hn)).mono (Nat.sub_le_sub_right h 1)

lemma crossTB (i : Fin d) :
    Cross (weight G) (G.w i) (fun x y => (read G y).t * (read G x).b i) := by
  by_cases h : 2 ≤ G.w i
  · have he := Cross.pair (w := weight G) (key G (.B ⟨i,h⟩)) (key G .T)
    simp only [weight_key,wt,Nat.sub_add_cancel (show 1 ≤ G.w i by omega)] at he
    simpa only [read,dif_pos h,mul_comm] using! he
  simp only [read,dif_neg h,mul_zero]
  exact .zero

lemma crossTC (i : Fin d) :
    Cross (weight G) (G.w i - 1) (fun x y => (read G y).t * (read G x).c i) := by
  by_cases h : 3 ≤ G.w i
  · have he := Cross.pair (w := weight G) (key G (.C ⟨i,h⟩)) (key G .T)
    simp only [weight_key,wt] at he
    rw [(G.degree i).antisymm h]
    simpa only [read,dif_pos h,mul_comm] using! he
  simp only [read,dif_neg h,mul_zero]
  exact .zero

lemma crossBin (i : Fin d) :
    Cross (weight G) (G.w i) (fun x y => bin (read G y).t * (read G x).c i) := by
  have h := (crossTC G i).right (key G .T)
  rw [weight_key,wt,Nat.add_sub_of_le (G.positive i)] at h
  have he (u v : ℝ) : bin u * v = (u * (u*v) - u*v)/2 := by unfold bin; ring
  simp only [he]
  exact (h.sub ((crossTC G i).mono (Nat.sub_le _ _))).half

lemma join_law (l : Fin (dim G)) :
    Cross (weight G) (weight G l) (fun x y => join G x y l - (x l + y l)) := by
  revert l
  refine all_keys G ?_
  intro s
  have e (x y : Vec (dim G)) :
      join G x y (key G s) - (x (key G s) + y (key G s)) =
      ((read G x).op (read G y)).get s - ((read G x).get s + (read G y).get s) := by
    simp [join]
  simp only [e,weight_key]
  cases s with
  | T | C _ =>
    simp only [Jet.get,Jet.op,Pi.add_apply,sub_self]
    exact .zero
  | A i =>
    have h := (crossB G (err_law G i) (G.degree i)).right (key G .T)
    rw [weight_key,wt,Nat.add_sub_of_le (G.positive i)] at h
    have he (a b c e f g t : ℝ) :
        a + t * (b+c) + e - (f+g) = a - (f+g) + (t*b+t*c) + e := by ring
    simp only [wt,Jet.get,Jet.op,Pi.add_apply,Pi.smul_apply,smul_eq_mul,he]
    exact ((crossA G (G.law i)).add ((crossTB G i).add h)).add (crossBin G i)
  | B i =>
    have he (a b c e : ℝ) : a+b+c+e-(a+b) = c+e := by ring
    simp only [wt,Jet.get,Jet.op,Pi.add_apply,Pi.smul_apply,smul_eq_mul,he]
    exact (crossTC G i).add (crossB G (err_law G i) (G.degree i))

lemma join_ordered (x y : Vec (dim G))
    (h : ∀ i j, x i ≠ 0 → y j ≠ 0 → i ≤ j) : join G x y = x + y := by
  have ho (s r : Slot G) (hs : (read G x).get s ≠ 0) (hr : (read G y).get r ≠ 0) :
      key G s ≤ key G r := h _ _ (by simpa using hs) (by simpa using hr)
  have ha : G.mul (read G x).a (read G y).a = (read G x).a + (read G y).a := by
    apply G.ordered
    intro i j hi hj
    by_contra! he
    exact (key_A G he).not_ge (ho (.A i) (.A j) hi hj)
  have he : err G (read G x).b (read G y).a = 0 := by
    by_cases hb : (read G x).b = 0
    · simp [err,hb]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
    have hi' : 2 ≤ G.w i := le_of_not_gt (fun h' => hi ((read G x).hb i h'))
    have hy : G.level 2 (read G y).a := by
      intro j hj
      by_contra hn
      exact (key_AB G hj ⟨i,hi'⟩).not_ge (ho (.B ⟨i,hi'⟩) (.A j) hi hn)
    simp [err,mul_high G _ hy]
  have ht (ht : (read G y).t ≠ 0) : (read G x).b = 0 ∧ (read G x).c = 0 := by
    constructor
    · ext i
      by_contra hi
      have hi' : 2 ≤ G.w i := le_of_not_gt (fun h' => hi ((read G x).hb i h'))
      exact (key_time G (.B ⟨i,hi'⟩) (by simp)).not_ge (ho _ .T hi ht)
    ext i
    by_contra hi
    have hi' : 3 ≤ G.w i := le_of_not_gt (fun h' => hi ((read G x).hc i h'))
    exact (key_time G (.C ⟨i,hi'⟩) (by simp)).not_ge (ho _ .T hi ht)
  funext l
  revert l
  refine all_keys G ?_
  intro s
  rw [join, pack_key, Pi.add_apply, ← read_get x s, ← read_get y s]
  by_cases ht' : (read G y).t = 0
  · cases s <;> simp [Jet.get, Jet.op, he, ha, ht',bin]
  obtain ⟨hb,hc⟩ := ht ht'
  cases s <;> simp [Jet.get, Jet.op, err, ha, hb, hc]

def H : Model (dim G) where
  w := weight G
  positive _ := wt_pos _
  degree _ := wt_bound _
  sorted := ordered_weight G
  mul := join G
  assoc x y z := by
    apply ext_read G
    simp only [read_join,Jet.assoc]
  ordered := join_ordered G
  law := join_law G
  mul_integral {x y} hx hy := by
    rw [integer_read,read_join]
    exact ((integer_read G x).mp hx).op ((integer_read G y).mp hy)

@[simp] lemma read_mul (x y : Vec (dim G)) :
    read G ((H G).mul x y) = (read G x).op (read G y) := read_join G x y

#print axioms join_law
#print axioms join_ordered
#print axioms H
end Cyclic.Control.Period
