import ControlPeriodLaw

/-! Explicit commutators of the suspended coordinate generators. -/
noncomputable section
namespace Cyclic.Control.Period
open Coord
set_option autoImplicit false
variable {d : ℕ} {G : Model d}

lemma comm_flip (x y : Vec d) : G.comm y x = -G.comm x y := by
  have he : G.comm y x = G.inv (G.comm x y) := by
    rw [Model.comm,Model.comm,G.inv_prod (G.mul x y) (G.inv (G.mul y x)),G.inv_inv]
  have h : G.mul (G.comm y x) (G.comm x y) = 0 := by rw [he,G.inv_mul]
  rw [mul_high G _ (G.level_comm (G.level_one _) (G.level_one _))] at h
  exact eq_neg_of_add_eq_zero_left h

lemma lev_sub {n : ℕ} {a b : Vec d} (ha : G.level n a) (hb : G.level n b) :
    G.level n (a - b) := by
  intro i hi
  simp only [Pi.sub_apply,ha i hi,hb i hi,sub_self]

lemma err_highest {c : Vec d} (hc : G.level 3 c) (y : Vec d) : err G c y = 0 := by
  ext i
  exact sub_eq_zero.mpr (G.mul_low hc (G.level_one y) i (Nat.lt_succ_of_le (G.degree i)))

def gen (G : Model d) (s : Slot G) (v : ℝ) : Jet G :=
  read G (axis (key G s) v)

lemma gen_get (s r : Slot G) (v : ℝ) :
    (gen G s v).get r = if r = s then v else 0 := by simp [gen,key,axis]

@[simp] lemma gen_t (s : Slot G) (v : ℝ) :
    (gen G s v).t = if Slot.T = s then v else 0 := gen_get s .T v

@[simp] lemma gen_a (s : Slot G) (v : ℝ) :
    (gen G s v).a = match s with
    | .A i => axis i v
    | _ => 0 := by
  funext i
  have h : (gen G s v).a i = if Slot.A i = s then v else 0 := gen_get s (.A i) v
  cases s <;> simp [h,axis]

@[simp] lemma gen_b (s : Slot G) (v : ℝ) :
    (gen G s v).b = match s with
    | .B i => axis i.val v
    | _ => 0 := by
  funext i
  by_cases hi : 2 ≤ G.w i
  · have h : (gen G s v).b i = if Slot.B ⟨i,hi⟩ = s then v else 0 :=
      gen_get s (.B ⟨i,hi⟩) v
    cases s with
    | B j => obtain ⟨j,hj⟩ := j; simp [h,axis]
    | _ => simp [h]
  rw [(gen G s v).hb _ (not_le.mp hi)]
  cases s with
  | B j => exact (if_neg (show i ≠ j.val from fun e => hi (e.symm ▸ j.property))).symm
  | _ => rfl

@[simp] lemma gen_c (s : Slot G) (v : ℝ) :
    (gen G s v).c = match s with
    | .C i => axis i.val v
    | _ => 0 := by
  funext i
  by_cases hi : 3 ≤ G.w i
  · have h : (gen G s v).c i = if Slot.C ⟨i,hi⟩ = s then v else 0 :=
      gen_get s (.C ⟨i,hi⟩) v
    cases s with
    | C j => obtain ⟨j,hj⟩ := j; simp [h,axis]
    | _ => simp [h]
  rw [(gen G s v).hc _ (not_le.mp hi)]
  cases s with
  | C j => exact (if_neg (show i ≠ j.val from fun e => hi (e.symm ▸ j.property))).symm
  | _ => rfl

lemma comm_eq_of_op {s r : Slot G} {u v : ℝ} (p : Jet G)
    (h : (gen G s u).op (gen G r v) = p.op ((gen G r v).op (gen G s u))) :
    (H G).comm (axis (key G s) u) (axis (key G r) v) = pack p := by
  have he : (H G).mul (axis (key G s) u) (axis (key G r) v) =
      (H G).mul (pack p) ((H G).mul (axis (key G r) v) (axis (key G s) u)) := by
    apply ext_read G
    simp only [read_mul,read_pack]
    exact h
  rw [Model.comm,he,Model.mul_inv_cancel_right]

def delta (p q : Jet G) : Jet G where
  t := 0
  a := G.comm p.a q.a
  b := err G p.b q.a - err G q.b p.a
  c := 0
  hb := lev_sub (err_high G _ _) (err_high G _ _)
  hc := G.level_zero _

lemma comm_static {s r : Slot G} (hs : s ≠ .T) (hr : r ≠ .T) (u v : ℝ) :
    (H G).comm (axis (key G s) u) (axis (key G r) v) =
      pack (delta (gen G s u) (gen G r v)) := by
  apply comm_eq_of_op
  have hp : (gen G s u).t = 0 := by rw [gen_t,if_neg (Ne.symm hs)]
  have hq : (gen G r v).t = 0 := by rw [gen_t,if_neg (Ne.symm hr)]
  generalize gen G s u = p at hp ⊢
  generalize gen G r v = q at hq ⊢
  have hz := err_highest (lev_sub (central_err p.hb q.a) (central_err q.hb p.a))
  apply Jet.ext
  · simp [Jet.op,delta,hp,hq]
  · simp [Jet.op,delta,hp,hq,Model.comm,bin]
  · simp only [Jet.op,delta,hp,hq,zero_add,zero_smul,add_zero,hz]
    abel
  · simp [Jet.op,delta,add_comm]

def clockDelta (u : ℝ) (p : Jet G) : Jet G where
  t := 0
  a := (-u) • p.b + bin (-u) • p.c
  b := (-u) • p.c
  c := 0
  hb := lev_scale (G.level_mono (by decide) p.hc) _
  hc := G.level_zero _

lemma comm_clock (r : Slot G) (u v : ℝ) :
    (H G).comm (axis (key G .T) u) (axis (key G r) v) =
      pack (clockDelta u (gen G r v)) := by
  apply comm_eq_of_op
  have hh (x : Vec d) : err G 0 x = 0 := by simp [err]
  cases r with
  | T | A i =>
    apply Jet.ext <;> simp [Jet.op,clockDelta,hh,add_comm]
  | B i | C i =>
    have hl : G.level 2 (axis i.val v) := G.level_mono
      (by have := i.property; omega) (G.axis_level _ _)
    have hz (x : Vec d) (s : ℝ) : G.mul x (s • axis i.val v) = x + s • axis i.val v :=
      mul_high G x (lev_scale hl s)
    apply Jet.ext <;> simp [Jet.op,clockDelta,err,hz,bin] <;>
      ext k <;> simp only [Pi.add_apply,Pi.smul_apply,Pi.zero_apply,Pi.neg_apply,
        smul_eq_mul] <;> ring

#print axioms comm_static
#print axioms comm_clock
end Cyclic.Control.Period
