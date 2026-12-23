import OrdersCoefficientsMetric

/-! Reflection with unrestricted errors. Each new bit doubles the radius
and adds one bit to an integral box. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Completion Denom.Exact
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [AddCommGroup V]
variable {k d b n t : ℕ}

lemma reflected_diff (q : H → V) (i : Fin k) (h : Fin k → H) (x t : H) :
    face q univ (Function.update h i t) x =
      face q univ h x - face q univ (h+Pi.single i (-t)) (x+t) := by
  have hs (v : Fin k → H) (y : H) : face q univ v y =
      face q (univ.erase i) v y - face q (univ.erase i) v (y+v i) := by
    have he := face_insert q (notMem_erase i univ) v y
    rwa [insert_erase (mem_univ i)] at he
  have ht (a : H) : face q (univ.erase i) (Function.update h i t) a =
      face q (univ.erase i) h a := by
    apply face_congr
    intro j hj
    exact Function.update_of_ne (mem_erase.mp hj).1 t h
  rw [hs,hs,hs,ht,ht,Function.update_self,face_single _ (notMem_erase i _),
    face_single _ (notMem_erase i _),Pi.add_apply,Pi.single_eq_same,
    show x+t+(h i+ -t) = x+h i by abel]
  abel

def part (S : H → Prop) (q : H → V) (P : ℕ → V → Prop) (s : Word k) (x : Params k H) :=
  P s.card (face q univ x.1 x.2) ∧ ∀ w ⊆ s, S (slot w x)

variable [Fintype H]

lemma reflect_step (S : H → Prop) (q : H → V) (P : ℕ → V → Prop)
    (hp : ∀ j x y, P j x → P j y → P (j+1) (x-y)) {s : Word k} {i : Fin k} (hi : i ∉ s) :
    (pr (part S q P s))^2 ≤ pr (part S q P (insert i s)) := by
  apply (translate_sq (part S q P s) (shiftBase i)).trans
  let Q := fun z : Params k H × H => part S q P (insert i s) z.1
  rw [← Cube.pr_pad (part S q P (insert i s)) H,← Cube.pr_equiv (swapStep_inv i).toPerm Q]
  apply Cube.pr_mono
  rintro ⟨⟨h,x⟩,t⟩ ⟨hx,hy⟩
  simp only [shiftBase,AddMonoidHom.mk'_apply,Prod.mk_add_mk] at hy
  change part S q P (insert i s) (Function.update h i t,x)
  constructor
  · rw [card_insert_of_notMem hi,reflected_diff]
    exact hp _ _ _ hx.1 hy.1
  · have hz (u : Fin k → H) (a : H) : face (fun _ => (0:ℤ)) univ u a = 0 := by
      simp [face,variation]
    exact (reflected (q := fun _ => (0:ℤ)) (h := h) (x := x) (t := t) (i := i)
      (R := S) (s := s) ⟨hz _ _,hx.2⟩ ⟨hz _ _,hy.2⟩).2

theorem reflect (A S : H → Prop) (q : H → V) (P : ℕ → V → Prop)
    (hp : ∀ j x y, P j x → P j y → P (j+1) (x-y)) :
    (pr (fun x : Params k H => event A q (P 0) x ∧ S x.2))^(2^k) ≤
      pr (event (k := k) S q (P k)) := by
  have hstep (s : Word k) :
      (pr (fun x : Params k H => event A q (P 0) x ∧ S x.2))^(2^s.card) ≤
        pr (part S q P s) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [card_empty,pow_zero,pow_one]
      apply Cube.pr_mono
      rintro ⟨h,x⟩ ⟨⟨-,ha⟩,hx⟩
      refine ⟨?_,fun w hw => ?_⟩
      · rw [face_univ,card_empty]; exact ha
      · rw [subset_empty.mp hw]
        simpa only [slot,Gowers.vertex_empty] using hx
    | @insert i s hi ih =>
      rw [card_insert_of_notMem hi,pow_succ,pow_mul]
      exact (pow_le_pow_left₀ (pow_nonneg (Cube.pr_range _).1 _) ih 2).trans
        (reflect_step _ _ _ hp hi)
  have ht := hstep univ
  rw [card_univ,Fintype.card_fin] at ht
  apply ht.trans
  apply Cube.pr_mono
  rintro ⟨h,x⟩ ⟨ha,hr⟩
  rw [card_univ,Fintype.card_fin,face_univ] at ha
  exact ⟨fun w => hr w (subset_univ _),ha⟩

lemma thick_sub {B : Balls V} {x y : V} {P : Fin d → V}
    (hx : Thick B t (IBox b P) x) (hy : Thick B t (IBox b P) y) :
    Thick B (2*t) (IBox (b+1) P) (x-y) := by
  obtain ⟨u,hu,hx⟩ := hx
  obtain ⟨v,hv,hy⟩ := hy
  refine ⟨_,hu.sub hv,?_⟩
  rw [sub_sub_sub_comm,two_mul]
  exact B.minus hx hy

theorem reflect_integral (A S : H → Prop) (q : H → V) (B : Balls V) (P : Fin d → V) :
    (pr (fun x : Params k H => event A q (Thick B t (IBox b P)) x ∧ S x.2))^(2^k) ≤
      pr (event (k := k) S q (Thick B (2^k*t) (IBox (b+k) P))) := by
  let R := fun j => Thick B (2^j*t) (IBox (b+j) P)
  have hs (j : ℕ) (x y : V) (hx : R j x) (hy : R j y) : R (j+1) (x-y) := by
    unfold R
    rw [pow_succ',mul_assoc,← Nat.add_assoc]
    exact thick_sub hx hy
  simpa only [R,pow_zero,one_mul,Nat.add_zero] using reflect (k := k) A S q R hs

#print axioms reflect
#print axioms reflect_integral
end Cyclic.Orders.Coefficients
end
