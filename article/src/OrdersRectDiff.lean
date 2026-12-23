import OrdersRectCount
import OrdersOrderedBasic

/-! Ordered differences. The error discarded by this operation actually
uses a single prototype at each prefix position. -/
noncomputable section
namespace Cyclic.Orders.Rect
open Sharp Sharp.Select Ordered Partners
open Cube (pr pr_mono pr_partial)
open scoped Classical
set_option autoImplicit false
variable {H U V : Type} [AddCommGroup U] [AddCommGroup V] {m r n : ℕ}

def sweep : {m : ℕ} → (Fin m → H) → Row m H U → Row m H U
  | 0, _, F => F
  | m+1, q, F => fun p => sweep (m := m) (Fin.tail q)
      (slice F (p 0) - slice F (q 0)) (Fin.tail p)

lemma slice_sweep (q : Fin (m+1) → H) (F : Row (m+1) H U) (a : H) :
    slice (sweep q F) a = sweep (Fin.tail q) (slice F a - slice F (q 0)) := by
  funext p
  simp only [slice,sweep,Fin.cons_zero,Fin.tail_cons]

lemma sweep_add (q : Fin m → H) (F G : Row m H U) :
    sweep q (F + G) = sweep q F + sweep q G := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext p
    have h : slice (F + G) (p 0) - slice (F + G) (q 0) =
        (slice F (p 0) - slice F (q 0)) + (slice G (p 0) - slice G (q 0)) := by
      funext i
      simp only [slice,Pi.add_apply,Pi.sub_apply]
      abel
    simp only [sweep,Pi.add_apply,h,ih]

lemma sweep_sub (q : Fin m → H) (F G : Row m H U) :
    sweep q (F - G) = sweep q F - sweep q G := by
  rw [eq_sub_iff_add_eq,← sweep_add,sub_add_cancel]

lemma sweep_map [Module ℚ U] [Module ℚ V] (q : Fin m → H) (L : U →ₗ[ℚ] V)
    (F : Tab m r H U) :
    sweep q (fun p x z => L (F p x z)) = fun p x z => L (sweep q F p x z) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext p
    have h : slice (fun p x z => L (F p x z)) (p 0) - slice (fun p x z => L (F p x z)) (q 0)
        = fun y x z => L ((slice F (p 0) - slice F (q 0)) y x z) := by
      funext y x z
      simp only [slice,map_sub,Pi.sub_apply]
    simp only [sweep,h,ih]

lemma discard (q : Fin m → H) (F : Tab m r H U) : E m r n (F - sweep q F) := by
  induction m with
  | zero =>
    rw [sweep,sub_self]
    exact E.zero
  | succ m ih =>
    refine E_succ.mpr ⟨fun _ => slice F (q 0),fun t => ⟨⟨0,by positivity⟩,?_⟩⟩
    change E m r n (slice F t - slice (sweep q F) t - slice F (q 0))
    rw [slice_sweep,sub_right_comm]
    exact ih _ _

lemma sweep_E (q : Fin m → H) {F : Tab m r H U} (h : E m r n F) : E m r n (sweep q F) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    obtain ⟨P,hP⟩ := E_succ.mp h
    refine E_succ.mpr ⟨fun i => sweep (Fin.tail q) (P i - slice F (q 0)),fun t => ?_⟩
    obtain ⟨i,hi⟩ := hP t
    refine ⟨i,?_⟩
    rw [slice_sweep,← sweep_sub,sub_sub_sub_cancel_right]
    exact ih _ hi

lemma sweep_B [AddCommGroup H] (q : Fin m → H) {F : Tab m r H U} (h : B m r n F) :
    B m r (2^m*n) (sweep q F) := by
  induction m generalizing n with
  | zero => simpa [sweep] using h
  | succ m ih =>
    rw [pow_succ,mul_assoc,two_mul]
    have hle : n ≤ 2^m*(n+n) :=
      (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
    obtain ⟨hs,P,hP,hdef⟩ := B_succ.mp h
    refine B_succ.mpr ⟨fun t => ?_,fun i => sweep (Fin.tail q)
      (P (pairDecode (j := 0) hle i).1 - slice F (q 0)),fun i => ?_,fun t u => ?_⟩
    · rw [slice_sweep]
      exact ih _ ((hs t).sub (hs _))
    · exact ih _ ((hP _).sub (hs _))
    · obtain ⟨i,hi⟩ := hdef t u
      obtain ⟨j,hj⟩ := pair_surj (l := n) (j := 0) hle (i,⟨0,by decide⟩)
      refine ⟨j,?_⟩
      simp only [hj,slice_sweep,← sweep_add,← sweep_sub]
      have e : (slice F t - slice F (q 0)) + (slice F u - slice F (q 0)) -
          (slice F (t+u) - slice F (q 0)) - (P i - slice F (q 0)) =
          slice F t + slice F u - slice F (t+u) - P i := by abel
      rw [e]
      exact (sweep_E _ hi).mono hle

variable [AddCommGroup H] [Fintype H]

def loss (m : ℕ) := 2^m - 1

lemma collide (k : H → Idx n) : eps n ≤ pr (fun p : H × H => k p.1 = k p.2) := by
  have hc := Counting.collision_values k
  rw [Cube.le_pr,Counting.size_prod,eps]
  simp only [Counting.size,Idx,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at hc ⊢
  rw [one_div,inv_mul_le_iff₀ (by positivity),←sq]
  exact hc

lemma sweep_mass {F : Tab m r H U} (h : E m r n F) :
    eps (loss m * n) ≤ pr (fun z : (Fin m → H) × (Fin m → H) =>
      BottomErr r (2^m*n) (sweep z.1 F z.2)) := by
  induction m generalizing n with
  | zero =>
    have h0 := E_zero.mp h
    have he : (fun z : (Fin 0 → H) × (Fin 0 → H) =>
        BottomErr r (2^0*n) (sweep z.1 F z.2)) = fun _ => True := by
      funext z
      rw [Subsingleton.elim z.2 Fin.elim0,sweep,pow_zero,one_mul]
      exact propext (iff_true_intro h0)
    rw [he,Cube.pr_num,Cube.num_univ,div_self (Counting.size_pos _).ne']
    simp [eps,loss]
  | succ m ih =>
    obtain ⟨P,hP⟩ := E_succ.mp h
    choose k hk using hP
    let e : (H × H) × (Fin m → H) × (Fin m → H) ≃ (Fin (m+1) → H) × (Fin (m+1) → H) :=
      { toFun := fun z => (Fin.cons z.1.1 z.2.1,Fin.cons z.1.2 z.2.2)
        invFun := fun z => ((z.1 0,z.2 0),Fin.tail z.1,Fin.tail z.2)
        left_inv := by intro z; simp
        right_inv := by intro z; simp }
    have he : loss (m+1)*n = n + loss m * (n+n) := by
      have ht : 0 < (2:ℕ)^m := by positivity
      have hr : loss (m+1) = 1 + (loss m + loss m) := by unfold loss; rw [pow_succ]; omega
      rw [hr]
      ring
    rw [he,← eps_mul,← reparam e (fun z => BottomErr r (2^(m+1)*n) (sweep z.1 F z.2))]
    refine (mul_le_mul_of_nonneg_right (collide k) (eps_pos _).le).trans
      (pr_partial _ (fun i z => BottomErr r (2^(m+1)*n) (sweep (e (i,z)).1 F (e (i,z)).2)) ?_)
    rintro ⟨a,b⟩ (hab : k a = k b)
    have ha := hk a
    rw [hab] at ha
    have hc := (hk b).sub ha
    rw [sub_sub_sub_cancel_right] at hc
    simpa only [e,Equiv.coe_fn_mk,sweep,Fin.cons_zero,Fin.tail_cons,pow_succ,mul_assoc,two_mul]
      using ih hc

#print axioms sweep_B
#print axioms sweep_mass
end Cyclic.Orders.Rect
end
