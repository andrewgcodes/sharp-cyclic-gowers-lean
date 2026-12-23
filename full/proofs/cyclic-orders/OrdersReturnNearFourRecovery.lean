import OrdersReturnNearFourMerge

/-! Translation and two tag collisions preserve popular original
fibres. A vertical Freiman lift is taken only on these fibres, after
freezing the common partner and pruning. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false
namespace PairProof
variable {n l j r s m d p b t e k A C L : ℕ}
variable {H X Y V : Type}

variable {F q : ZMod p → ZMod p → ℝ} {D : ZMod p × ZMod p → Prop}

lemma aligned [NeZero p] (P : Palette j F) (M : Matched m d F)
    (hs : eps n ≤ pr (fun y => D y ∧ F y.1 y.2 = q y.1 y.2)) :
    ∃ (h : ZMod p) (i : Fin (2^j)) (v : Vec M.r),
      eps (n+m+j+m) ≤ pr (fun y => D y ∧ F y.1 y.2 = q y.1 y.2 ∧
        M.S (y.1-h) ∧ P.key (y.1-h) h = i ∧ M.Z (y.1-h) = M.Z y.1 + v) := by
  let R := fun y h => (D y ∧ F y.1 y.2 = q y.1 y.2) ∧ M.S (y.1-h)
  have he : eps (n+m) ≤ pr (fun a : (ZMod p × ZMod p) × ZMod p => R a.1 a.2) := by
    apply Return.join _ R hs
    intro y hy
    simp only [R,hy,true_and,Cube.pr_sub]
    exact M.pop
  obtain ⟨h,hh⟩ := Return.freeze R he
  obtain ⟨i,hi⟩ := Return.pigeon _ (fun y => P.key (y.1-h) h) hh
  obtain ⟨g,hg⟩ := encode (defect M.Z) M.hz.regular
  obtain ⟨v,hv⟩ := Return.pigeon _ (fun y => g (y.1-h,h)) hi
  obtain ⟨a,_,ha⟩ := Cube.pr_exists ((eps_pos _).trans_le hv)
  refine ⟨h,i,defect M.Z (a.1-h,h) - M.Z h,hv.trans (pr_mono ?_)⟩
  intro y hy
  refine ⟨hy.1.1.1.1,hy.1.1.1.2,hy.1.1.2,hy.1.2,?_⟩
  rw [← hg _ _ (hy.2.trans ha.symm),defect,sub_add_cancel]
  abel

lemma vertical (h : GraphLifts) (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {n p : ℕ} [Fact (Nat.Prime p)], 2 ≤ n →
    ∀ {D E : ZMod p × ZMod p → Prop} {q : ZMod p → ZMod p → ℝ},
      Separate D q → (∀ y,E y → D y) → eps (A*n) ≤ pr E →
      ∀ (tag : ZMod p → ZMod p → Fin (2^(A*n))),
      ∃ (S : ZMod p × ZMod p → Prop) (y : ZMod p) (r : ℕ)
        (Z : ZMod p → Vec r) (M : Vec r →ₗ[ℝ] ℝ) (c : ℝ),
        eps (C*n) ≤ pr S ∧ Lifts (C*n) Z ∧ ∀ a x, S (a,x) →
          E (a,x) ∧ E (a,y) ∧ tag a x = tag a y ∧ q a y = c + M (Z a) := by
  obtain ⟨B,hB,hb⟩ := h (8*A) (by omega)
  refine ⟨B+8*A,by omega,?_⟩
  intro n p _ hn D E q hq hD hp tag
  obtain ⟨y,hy⟩ := Return.collide (fun a x => E (a,x)) tag hp
  let U := fun a x => E (a,x) ∧ E (a,y) ∧ tag a x = tag a y
  let W a := eps (8*A*n) ≤ pr (U a)
  have hw : eps (8*A*n) ≤ pr W := by
    have hx := Return.many U (by have := Nat.mul_pos hA (by omega : 0 < n); omega) hy
    rw [show 2*(2*(A*n+A*n)) = 8*A*n by ring] at hx
    exact hx
  have hm (a) (ha : W a) : D (a,y) := by
    obtain ⟨_,_,he,_⟩ := Cube.pr_exists ((eps_pos _).trans_le ha)
    exact hD _ he
  have hfr : Freiman W (fun a => q a y) :=
    fun a b c d ha hb hc hd => hq.2 y a b c d (hm _ ha) (hm _ hb) (hm _ hc) (hm _ hd)
  obtain ⟨S,hs,hS,r,Z,M,c,hz,hv⟩ := hb _ hn W (fun a => q a y) hw hfr
  refine ⟨fun z => S z.1 ∧ U z.1 z.2,y,r,Z,M,c,?_,
    lift_up hz (Nat.mul_le_mul_right n (Nat.le_add_right _ _)),?_⟩
  · rw [add_mul]
    exact Return.join S (fun a x => S a ∧ U a x) hS fun a ha =>
      (hs a ha).trans (pr_mono fun x hx => ⟨ha,hx⟩)
  · rintro a x ⟨ha,hx,hy',he⟩
    exact ⟨hx,hy',he,hv _ ha⟩

lemma merge_tag [NeZero p] (P : Palette j F) (M : Matched m d F)
    (h : ZMod p) (f : ZMod p → ℝ) (hf : (Cube.values f).card ≤ 2^l) (hn : m+l+j ≤ n) :
    ∃ tag : ZMod p → ZMod p → Fin (2^n), ∀ a x y, tag a x = tag a y →
      M.tag (a-h) x = M.tag (a-h) y ∧ f x = f y ∧
        discrepancy P (a-h) h x = discrepancy P (a-h) h y := by
  obtain ⟨g,hg⟩ := encode f hf
  choose q hq using fun a => encode _ (P.small (a-h) h)
  have he (a) := encode_type (fun x => ((M.tag (a-h) x,g x),q a x)) (n := n)
    (by simp only [Fintype.card_prod,Fintype.card_fin,← pow_add]; exact power_mono hn)
  choose u hu using he
  refine ⟨u,fun a x y hxy => ?_⟩
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (hu _ _ _ hxy)
  exact ⟨(Prod.mk.inj h₁).1,hg _ _ (Prod.mk.inj h₁).2,hq _ _ _ h₂⟩

#print axioms aligned
#print axioms vertical
end PairProof
end Cyclic.Orders.NearFour
end
