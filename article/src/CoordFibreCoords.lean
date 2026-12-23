import CoordFibreLaw

/-! Ordering of the basis in the sparse extension. -/
noncomputable section
namespace Cyclic.Coord.Fibre
open Resolution Finset
set_option autoImplicit false
variable {d : ℕ}

inductive Id (d : ℕ)
  | time
  | base (i : Fin d)
  | a (i : Fin d)
  | linZ (i : Fin d)
  | linX (i : Fin d)
  | linT
  | unit
  deriving Fintype, DecidableEq

def dim (d : ℕ) := Fintype.card (Id d)
lemma dim_eq (d : ℕ) : dim d = 4*d + 3 := by
  rw [dim,← Fintype.card_congr (Id.proxyTypeEquiv d)]
  simp
  omega

def Elt.get (u : Elt d) : Id d → ℝ
  | .time => u.t
  | .base i => u.g i
  | .a i => u.A i
  | .linZ i => u.D i
  | .linX i => u.B i
  | .linT => u.b
  | .unit => u.c

namespace Base
variable (Y : Base d)

def rank : Id d → ℕ
  | .time => d
  | .base i => if Y.G.w i = 1 then i.val else d+2+i.val
  | .a _ | .linZ _ => d+1
  | .linX _ | .linT => 2*d+2
  | .unit => 2*d+3

def weight : Id d → ℕ
  | .time | .a _ | .linZ _ => 1
  | .base i => Y.G.w i
  | .linX _ | .linT => 2
  | .unit => 3

lemma rank_eq (s : Id d) :
    Y.weight s = if Y.rank s ≤ d+1 then 1 else if Y.rank s ≤ 2*d+2 then 2 else 3 := by
  cases s with
  | base i =>
    have := Y.low i
    have := Y.G.positive i
    simp only [weight,rank]
    split_ifs <;> omega
  | _ => simp [weight,rank,show ¬2*d+2 ≤ d+1 by omega,show ¬2*d+3 ≤ d+1 by omega]

lemma rank_weight {s t : Id d} (h : Y.rank s ≤ Y.rank t) : Y.weight s ≤ Y.weight t := by
  rw [Y.rank_eq s,Y.rank_eq t]
  split_ifs <;> omega

def order : Fin (dim d) ≃ Id d :=
  let e := (Fintype.equivFin (Id d)).symm
  (Tuple.sort (fun j => Y.rank (e j))).trans e

def key (s : Id d) : Fin (dim d) := Y.order.symm s
def w (i : Fin (dim d)) := Y.weight (Y.order i)

@[simp] lemma w_key (s : Id d) : Y.w (Y.key s) = Y.weight s := by simp [w,key]
lemma order_mono : Monotone (fun i => Y.rank (Y.order i)) :=
  Tuple.monotone_sort (fun j => Y.rank ((Fintype.equivFin (Id d)).symm j))
lemma rank_mono {a b} (h : Y.key a ≤ Y.key b) : Y.rank a ≤ Y.rank b := by
  simpa [key] using Y.order_mono h

def pack (u : Elt d) : Vec (dim d) := fun i => u.get (Y.order i)
def read (x : Vec (dim d)) : Elt d where
  t := x (Y.key .time)
  g i := x (Y.key (.base i))
  A i := x (Y.key (.a i))
  D i := x (Y.key (.linZ i))
  B i := x (Y.key (.linX i))
  b := x (Y.key .linT)
  c := x (Y.key .unit)

lemma all_keys {P : Fin (dim d) → Prop} (h : ∀ s, P (Y.key s)) : ∀ i, P i := by
  intro i
  simpa [key] using h (Y.order i)
@[simp] lemma pack_key (u : Elt d) (s : Id d) : Y.pack u (Y.key s) = u.get s := by
  simp [pack,key]
@[simp] lemma read_get (x : Vec (dim d)) (s : Id d) : (Y.read x).get s = x (Y.key s) := by
  cases s <;> rfl
@[simp] lemma pack_read (x : Vec (dim d)) : Y.pack (Y.read x) = x := by
  ext; simp [pack,key]
@[simp] lemma read_pack (u : Elt d) : Y.read (Y.pack u) = u := by
  ext <;> simp [read,Elt.get]
@[simp] lemma read_zero : Y.read 0 = 0 := rfl
@[simp] lemma pack_zero : Y.pack 0 = 0 := Y.pack_read 0

lemma pack_inj {u v : Elt d} (h : Y.pack u = Y.pack v) : u = v := by
  simpa using congrArg Y.read h

lemma read_inj {x y : Vec (dim d)} (h : Y.read x = Y.read y) : x = y := by
  simpa using congrArg Y.pack h

lemma read_add (x y : Vec (dim d)) :
    Y.read (x+y) = ⟨(Y.read x).t+(Y.read y).t,(Y.read x).g+(Y.read y).g,
      (Y.read x).A+(Y.read y).A,(Y.read x).D+(Y.read y).D,(Y.read x).B+(Y.read y).B,
      (Y.read x).b+(Y.read y).b,(Y.read x).c+(Y.read y).c⟩ := rfl

lemma int_iff (x : Vec (dim d)) : integral x ↔ Integer (Y.read x) := by
  constructor
  · intro h
    exact ⟨h _,fun i => h _,fun i => h _,fun i => h _,fun i => h _,h _,h _⟩
  · rintro ⟨ht,hg,ha,hd,hB,hb,hc⟩
    unfold integral
    refine Y.all_keys ?_
    intro s
    cases s with
    | time => exact ht
    | base i => exact hg i
    | a i => exact ha i
    | linZ i => exact hd i
    | linX i => exact hB i
    | linT => exact hb
    | unit => exact hc

def join (u v : Vec (dim d)) := Y.pack (Y.op (Y.read u) (Y.read v))

lemma ordered_aux {a b : Elt d} (ho : ∀ i j, a.get i ≠ 0 → b.get j ≠ 0 → Y.rank i ≤ Y.rank j) :
    Y.op a b = ⟨a.t+b.t,a.g+b.g,a.A+b.A,a.D+b.D,a.B+b.B,a.b+b.b,a.c+b.c⟩ := by
  have hg : Y.G.mul a.g b.g = a.g + b.g := by
    apply Y.G.ordered
    intro i j hi hj
    have he := ho (.base i) (.base j) hi hj
    by_contra! h
    have hm := Y.G.sorted h.le
    have hp := Y.G.positive j
    simp only [rank] at he
    split_ifs at he <;> omega
  have hk : Y.K a.g b.g = 0 := sub_eq_zero.mpr hg
  have hz : dot b.D (Y.z a.g) = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases hw : Y.G.w i = 1
    · simp [z,vert,hw]
    by_cases h : a.g i = 0
    · simp [z,vert,h]
    have hD : b.D i = 0 := by
      by_contra h'
      have he := ho (.base i) (.linZ i) h h'
      simp only [rank,if_neg hw] at he
      omega
    rw [hD,zero_mul]
  have ht : b.t • a.A = 0 ∧ a.b*b.t = 0 ∧ b.t * dot a.A (Y.x b.g) = 0 := by
    by_cases ht : b.t = 0
    · simp [ht]
    have ha : a.A = 0 := by
      ext i
      by_contra hi
      have := ho (.a i) .time hi ht
      simp [rank] at this
    have hb : a.b = 0 := by
      by_contra hi
      have := ho .linT .time hi ht
      simp only [rank] at this
      omega
    simp [ha,hb]
  have hrest : Y.T b.g a.D = 0 ∧ dot a.A (Y.x b.g) = 0 ∧ dot a.B (Y.x b.g) = 0 ∧
      dot a.D (Y.x b.g) = 0 := by
    by_cases hh : Y.G.level 2 b.g
    · have e : Y.x b.g = 0 := by
        ext i
        by_cases hi : Y.G.w i = 1
        · simp [x,hor,hi,hh i (by omega)]
        simp [x,hor,hi]
      simp [e,Y.T_high hh]
    unfold Model.level at hh
    push Not at hh
    obtain ⟨i,hi,hb⟩ := hh
    have hwi : Y.G.w i = 1 := by have := Y.G.positive i; omega
    have h0 (s : Id d) (hs : d < Y.rank s) : a.get s = 0 := by
      by_contra h
      have he := ho s (.base i) h hb
      have he' : Y.rank s ≤ i.val := by simpa only [show Y.rank (.base i) = i.val by simp [rank,hwi]] using he
      omega
    have ha : a.A = 0 := funext fun j => h0 (.a j) (by simp [rank])
    have hd : a.D = 0 := funext fun j => h0 (.linZ j) (by simp [rank])
    have hB : a.B = 0 := funext fun j => h0 (.linX j) (by simp only [rank]; omega)
    simp [ha,hd,hB]
  simp [op,hg,hk,hz,ht.1,ht.2.1,hrest.1,hrest.2.1,hrest.2.2.1,hrest.2.2.2]

lemma ordered (u v : Vec (dim d))
    (h : ∀ i j, u i ≠ 0 → v j ≠ 0 → i ≤ j) : Y.join u v = u+v := by
  apply Y.read_inj
  rw [join,read_pack,read_add]
  apply Y.ordered_aux
  intro i j hi hj
  rw [read_get] at hi hj
  exact Y.rank_mono (h _ _ hi hj)

#print axioms ordered
end Base
end Cyclic.Coord.Fibre
