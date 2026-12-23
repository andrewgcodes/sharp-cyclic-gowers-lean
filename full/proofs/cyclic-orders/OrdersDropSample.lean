import OrdersDropProb
import OrdersNetworkDropMax

/-! Iterated independent comparisons in the fibres of an additive total.
The potential keeps the exact power of the density of each fibre. -/
noncomputable section
namespace Cyclic.Orders.Drop
open Finset Module Sharp Cube Ordered
open scoped Classical BigOperators
set_option autoImplicit false

variable {X Y V U : Type} [Fintype X] [Nonempty X] [AddCommGroup Y] [Fintype Y]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U] {α : ℝ} {b d l : ℕ}

def Cond (P : Y → Prop) (G : Y → Submodule ℚ V) (α : ℝ) :=
  ∀ L : Submodule ℚ V, (𝔼 y, if P y then (finrank ℚ ↥(L ⊓ G y) : ℝ) else 0)
    ≤ pr P * (α * finrank ℚ L)

lemma cond_quot (P : Y → Prop) (G : Y → Submodule ℚ V)
    (hd : ∀ y, finrank ℚ (G y) ≤ d) (ha : 0 < α) :
    ∃ W : Submodule ℚ V, (finrank ℚ W:ℝ) ≤ d / α ∧
      Cond P (fun y => (G y).map W.mkQ) α := by
  by_cases h : ∃ y, P y
  · let : Nonempty {y // P y} := ⟨⟨h.choose,h.choose_spec⟩⟩
    obtain ⟨W,hW,hc⟩ := Drop.choose (fun y : {y // P y} => G y) d (fun y => hd y) ha
    refine ⟨W,hW,fun L => ?_⟩
    rw [exp_subtype P (fun y => (finrank ℚ ↥(L ⊓ (G y).map W.mkQ):ℝ))]
    exact mul_le_mul_of_nonneg_left (hc L) (pr_range _).1
  · push Not at h
    refine ⟨⊥,by rw [finrank_bot,Nat.cast_zero]; positivity,fun L => ?_⟩
    simp [pr_exp,h]

omit [FiniteDimensional ℚ V] in
lemma Cond.step {P : Y → Prop} {G : Y → Submodule ℚ V} (h : Cond P G α) (ha : 0 < α)
    (L : Submodule ℚ V) (y : Y) (k : ℕ) :
    pr P ^ (k+1) * (1 - α^(k+1) * finrank ℚ L) ≤
      𝔼 j, if P (y+j) then pr P ^ k * (1 - α^k * finrank ℚ ↥(L ⊓ G (y+j))) else 0 := by
  let f := fun x => if P x then pr P ^ k * (1 - α^k * finrank ℚ ↥(L ⊓ G x)) else 0
  refine le_trans ?_ (Fintype.expect_equiv (Equiv.addLeft y) (fun j => f (y+j)) f
    (fun _ => rfl)).symm.le
  have he : (𝔼 x, f x) = pr P ^ k * (pr P - α ^ k *
      (𝔼 x, if P x then (finrank ℚ ↥(L ⊓ G x) : ℝ) else 0)) := by
    rw [mul_expect,pr_exp,←expect_sub_distrib,mul_expect]
    refine expect_congr rfl fun x _ => ?_
    by_cases hp : P x <;> simp [hp,f,pr_exp]
  rw [he]
  have h₁ := mul_le_mul_of_nonneg_left (h L) (pow_nonneg ha.le k)
  have h₂ := mul_le_mul_of_nonneg_left (sub_le_sub_left h₁ (pr P))
    (pow_nonneg (pr_range P).1 k)
  refine le_trans ?_ h₂
  rw [pow_succ,pow_succ]
  exact le_of_eq (by ring)

lemma sample_aux (P : X → Y → Prop) (W : X → Submodule ℚ V)
    (G : ∀ x, Y → Submodule ℚ (V ⧸ W x)) (h : ∀ x, Cond (P x) (G x) α) (ha : 0 < α)
    (S : X → Y → Prop) (R : ∀ x, Y → Submodule ℚ (V ⧸ W x)) (k : ℕ) :
    ∃ (j : Fin k → Y) (Q : X → Y → Prop),
      (𝔼 z : X × Y, if S z.1 z.2 then
        pr (P z.1) ^ k * (1 - α^k * finrank ℚ (R z.1 z.2)) else 0) ≤
          pr (fun z : X × Y => Q z.1 z.2) ∧
      ∀ x y, Q x y → S x y ∧ (∀ i, P x (y+j i)) ∧
        ∀ v ∈ R x y, (∀ i, v ∈ G x (y+j i)) → v = 0 := by
  induction k generalizing S R with
  | zero =>
    refine ⟨Fin.elim0,fun x y => S x y ∧ R x y = ⊥,?_,?_⟩
    · rw [pr_exp]
      apply expect_le_expect
      rintro ⟨x,y⟩ _
      by_cases hs : S x y
      · by_cases hr : R x y = ⊥
        · simp [hs,hr]
        · have hr' : 1 ≤ (finrank ℚ (R x y) : ℝ) := by
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Submodule.finrank_eq_zero.mp hr)
          simp [hs,hr,hr']
      · simp [hs]
    · rintro x y ⟨hs,hr⟩
      refine ⟨hs,fun i => Fin.elim0 i,fun v hv _ => ?_⟩
      rwa [hr,Submodule.mem_bot] at hv
  | succ k ih =>
    let f (j : Y) (z : X × Y) := if S z.1 z.2 ∧ P z.1 (z.2+j) then
      pr (P z.1) ^ k * (1 - α^k * finrank ℚ ↥(R z.1 z.2 ⊓ G z.1 (z.2+j))) else 0
    suffices hs : (𝔼 z : X × Y, if S z.1 z.2 then
        pr (P z.1) ^ (k+1) * (1 - α^(k+1) * finrank ℚ (R z.1 z.2)) else 0) ≤
        𝔼 j, 𝔼 z, f j z by
      obtain ⟨a,_,ha'⟩ := exists_le_of_le_expect univ_nonempty hs
      obtain ⟨j,Q,hQ,hq⟩ := ih (fun x y => S x y ∧ P x (y+a))
        (fun x y => R x y ⊓ G x (y+a))
      refine ⟨Fin.cons a j,Q,ha'.trans (le_trans (le_of_eq ?_) hQ),fun x y hxy => ?_⟩
      · refine expect_congr rfl fun z _ => ?_
        by_cases ht : S z.1 z.2 ∧ P z.1 (z.2+a) <;> simp only [f,ht]
      obtain ⟨⟨hs',ha''⟩,hj,hr⟩ := hq x y hxy
      refine ⟨hs',?_,fun v hv he => hr v ⟨hv,?_⟩ (fun i => ?_)⟩
      · intro i
        refine Fin.cases ?_ (fun k => ?_) i
        · simpa using ha''
        · simpa using hj k
      · simpa using he 0
      · simpa using he i.succ
    rw [expect_comm]
    apply expect_le_expect
    rintro ⟨x,y⟩ _
    by_cases hs : S x y
    · simpa only [f,hs,true_and,if_true] using (h x).step ha (R x y) y k
    · simp [f,hs]


lemma sample_numerical (P : X → Y → Prop) (hP : eps l ≤ pr (fun z : X × Y => P z.1 z.2))
    (D : X → Y → ℕ) (hD : ∀ x y, D x y ≤ d) (ha : 0 < α) (hb : α^b * d ≤ 1/2) :
    eps ((l+1)*(b+1)+1) ≤ (𝔼 z : X × Y, if P z.1 z.2 then
      pr (P z.1)^b * (1 - α^b * D z.1 z.2) else 0) := by
  have hh := pruneExp P (epos l).le hP
  rw [ehalf,emul,ehalf,pow_succ]
  refine le_trans (b:= (eps l / 2) ^ b *
    (pr (fun z : X × Y => P z.1 z.2 ∧ eps l / 2 ≤ pr (P z.1))) / 2)
    (by gcongr; exact pow_nonneg (half_pos (epos l)).le b) ?_
  rw [div_eq_mul_one_div,pr_exp,mul_expect,expect_mul]
  apply expect_le_expect
  rintro ⟨x,y⟩ _
  have hh' := (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (hD x y))
    (pow_nonneg ha.le b)).trans hb
  have ht : 1/2 ≤ 1 - α^b * (D x y:ℝ) := by linarith
  have h0 : 0 ≤ pr (P x) := (pr_range _).1
  by_cases hx : P x y
  · by_cases hd : eps l / 2 ≤ pr (P x)
    · simp only [hx,hd,and_self,if_true,mul_one]
      exact mul_le_mul (pow_le_pow_left₀ (half_pos (epos l)).le hd b) ht
        (by norm_num) (pow_nonneg h0 _)
    · simp only [hx,hd,and_false,if_false,if_true,mul_zero,zero_mul]
      exact mul_nonneg (pow_nonneg h0 _) (by linarith)
  · simp [hx]

lemma sample (P : X → Y → Prop) (hP : eps l ≤ pr (fun z : X × Y => P z.1 z.2))
    (M : X → Y → U →ₗ[ℚ] V) (hd : finrank ℚ U ≤ d) (ha : 0 < α)
    (hb : α^b * d ≤ 1/2) :
    ∃ (W : X → Submodule ℚ V) (j : Fin b → Y) (Q : X → Y → Prop),
      (∀ x, (finrank ℚ (W x):ℝ) ≤ d / α) ∧
      eps ((l+1)*(b+1)+1) ≤ pr (fun z : X × Y => Q z.1 z.2) ∧
      ∀ x y, Q x y → P x y ∧ (∀ i, P x (y+j i)) ∧
        ∀ v, (∀ i, M x y v = M x (y+j i) v) → M x y v ∈ W x := by
  choose W hW hC using fun x => cond_quot (P x) (fun y => (M x y).range)
    (fun y => (M x y).finrank_range_le.trans hd) ha
  let G := fun x y => (M x y).range.map (W x).mkQ
  obtain ⟨j,Q,hQ,hq⟩ := sample_aux P W G hC ha P G b
  have he := sample_numerical P hP (fun x y => finrank ℚ (G x y))
    (fun x y => (Submodule.finrank_map_le _ _).trans ((M x y).finrank_range_le.trans hd)) ha hb
  refine ⟨W,j,Q,hW,he.trans hQ,fun x y hxy => ?_⟩
  obtain ⟨hp,hj,hv⟩ := hq x y hxy
  refine ⟨hp,hj,fun v hh => (Submodule.Quotient.mk_eq_zero _).mp
    (hv _ ⟨M x y v,⟨v,rfl⟩,rfl⟩ (fun i => ?_))⟩
  exact ⟨M x y v,⟨v,(hh i).symm⟩,rfl⟩
end Cyclic.Orders.Drop
end
