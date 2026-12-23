import OrdersControlMultiDiff

/-! A one-variable jet can be formed while retaining a polynomial family
in the other variables. Its jth coefficient loses exactly j degrees. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Multi
open Nil Finset
open scoped Classical
set_option autoImplicit false
variable {a b d k m : ℕ} {G : Model d}

open Period

def push (t : ℝ) (x : Vec b) : Vec (b+1) := Fin.cons t x

@[simp] lemma push_zero (t : ℝ) (x : Vec b) : push t x 0 = t := by simp [push]
@[simp] lemma push_succ (t : ℝ) (x : Vec b) (i : Fin b) :
    push t x i.succ = x i := by simp [push]
@[simp] lemma push_tail (x : Vec (b+1)) : push (x 0) (Fin.tail x) = x := Fin.cons_self_tail _
@[simp] lemma push_origin : push 0 (0 : Vec b) = 0 := by
  funext i; cases i using Fin.cases <;> simp

lemma push_add (t u : ℝ) (x y : Vec b) : push (t+u) (x+y) = push t x + push u y := by
  funext i; cases i using Fin.cases <;> simp

lemma coeff_lower {f : Vec (b+1) → ℝ} (hf : (poly (b+1)).deg k f) (j : ℕ) :
    (poly b).deg (k-j) (fun x => coeff (fun t => f (push t x)) j) := by
  induction j generalizing k f with
  | zero =>
    rw [Nat.sub_zero]
    refine sub_poly (poly b) (p := push 0) ?_ hf
    intro i
    cases i using Fin.cases with
    | zero => simp only [push_zero]; exact (poly b).const _
    | succ i => simp only [push_succ]; exact coord i
  | succ j ih =>
    have hd := (Bin.Drop.change (G := flat (b+1) 0) (f := f) hf
      ((flat (b+1) 0).level_one (push 1 0))).1
    have e (t : ℝ) (x : Vec b) : (flat (b+1) 0).mul (push t x) (push 1 0) = push (t+1) x :=
      (push_add t 1 x 0).symm.trans (by rw [add_zero])
    simpa only [e,Nat.sub_sub,add_comm 1 j] using! ih hd

lemma uni_slice {f : Vec (b+1) → ℝ} (hf : (poly (b+1)).deg k f) (x : Vec b) :
    uni.deg k (fun t => f (push t x)) := by
  refine sub_poly uni (p := fun t => push t x) ?_ hf
  intro i
  cases i using Fin.cases with
  | zero => simp only [push_zero]; exact uni_id
  | succ i => simp only [push_succ]; exact uni.const _

def bundle (G : Model d) (c : ℝ) (p : Vec (b+1) → Vec d) (x : Vec b) :=
  (raw G).decode (pack G c (fun t => p (push t x)))

lemma bundle_lower {p : Vec (b+1) → Vec d} (hp : Multi.Lower G p) (c : ℝ) :
    Multi.Lower (H G) (bundle G c p) := by
  apply lower_decode (raw G)
  intro i
  apply keys G (P := fun j => (poly b).deg (weight G j - 1)
    (fun x => pack G c (fun t => p (push t x)) j)) _ _ i
  · change (poly b).deg _ (fun x => clock G (pack G c (fun t => p (push t x))))
    simp only [clock_pack]
    exact (poly b).const _
  intro j l
  rw [weight_key,Period.wt]
  change (poly b).deg _ (fun x => terms G (pack G c (fun t => p (push t x))) j l)
  simp only [terms_pack]
  rw [Nat.sub_right_comm]
  exact coeff_lower (hp j) _

@[simp] lemma bundle_tick (p : Vec (b+1) → Vec d) (c : ℝ) (x : Vec b) :
    tick G (bundle G c p x) = c := by simp [tick,bundle]

lemma bundle_at {p : Vec (b+1) → Vec d} (hp : Multi.Lower G p) (c : ℝ) (x : Vec b) (t : ℝ) :
    atTime G (bundle G c p x) t = p (push t x) := by
  rw [bundle,atTime,Raw.encode_decode]
  exact value_pack G (p := fun u => p (push u x)) (fun j => uni_slice (hp j) x) c t

lemma one_encode (R : Raw d) (x : Vec d) (i : Fin d) (hi : R.w i = 1) :
    R.encode x i = x i := by
  have h : R.Agree 1 x 0 := fun j hj => ((R.positive j).not_gt hj).elim
  simpa using R.encode_diff h i hi.le

lemma tick_eq (G : Model d) (x : Jet G) : tick G x = x (key G none) :=
  one_encode (raw G) x _ ((weight_key G none).trans rfl)

def ind (G : Model d) (i : Fin d) := key G (some ⟨i,⟨0,G.positive i⟩⟩)

lemma ind_weight (G : Model d) (i : Fin d) : (H G).w (ind G i) = G.w i := by
  change weight G _ = _
  rw [ind,weight_key,Period.wt,Nat.sub_zero]

lemma time_zero (G : Model d) (i : Fin d) (x : Jet G) :
    atTime G x 0 i = (raw G).encode x (ind G i) :=
  (recover G _ i ⟨0,G.positive i⟩)

lemma time_one (G : Model d) (i : Fin d) (hi : G.w i = 1) (x : Jet G) (s : ℝ) :
    atTime G x s i = x (ind G i) := by
  have h := value_lower G ((raw G).encode x) i
  rw [hi,Nat.sub_self] at h
  exact (uni_constant h s 0).trans ((time_zero G i x).trans
    (one_encode (raw G) _ _ ((ind_weight G i).trans hi)))

lemma time_int_iff (G : Model d) (x : Jet G) :
    integral x ↔ (∃ n : ℤ, tick G x = n) ∧ ∀ n : ℤ, integral (atTime G x n) := by
  refine ⟨fun hx => ⟨tick_int G hx,atTime_int G hx⟩,fun h => ?_⟩
  rw [← (raw G).encode_integral_iff x]
  have e : (raw G).encode x = pack G (tick G x) (atTime G x) :=
    ext_jet G (clock_pack G _ _).symm (fun s => (value_pack G (value_lower G _) _ s).symm)
  rw [e]
  exact integral_pack G h.1 fun n => by simpa using h.2 n

#print axioms bundle_lower
#print axioms time_int_iff
end Cyclic.Orders.Agreement.Multi
end
