import OrdersReturnNearFourPalette
import OrdersDropNearFourDefs
import OrdersRectNearFourClock
import OrdersGowersNearFourPredictDefs

/-! The first capacity comparison uses independent partners. Freeze
their sums and then the palette choices. The stack is one regular tuple
so that its translate tag is joint across all samples. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false
namespace PairProof
variable {n l j r s m d p b t e k A C L : ℕ}
variable {H X Y V : Type}

open Denom.Exact (IBox)

lemma lift_up {Z : ZMod p → Vec d} (hZ : Lifts n Z) (h : n ≤ l) : Lifts l Z :=
  ⟨hZ.size.trans h,fun x i => (hZ.bound x i).trans (pow_le_pow_right₀ (by norm_num) h),
    hZ.character,@fun _ => reg_mono hZ.regular h⟩

lemma stable_up [NeZero p] {Z : ZMod p → Vec d} (hZ : StableGrid n Z) (h : n ≤ l) :
    StableGrid l Z := by
  obtain ⟨E,hE,he⟩ := hZ
  exact ⟨E,(eps_le h).trans hE,fun x hx y hy v hv hk => he x hx y hy v hv (hk.trans (eps_le h))⟩

lemma power_mono {a b : ℕ} (h : a ≤ b) : (2:ℕ)^a ≤ 2^b :=
  Nat.pow_le_pow_right (by decide) h

lemma pack_tags [Fintype H] [Nonempty H] (f : Fin m → H → V)
    (h : ∀ i, (Cube.values (f i)).card ≤ 2^n) :
    (Cube.values (fun x i => f i x)).card ≤ 2^(m*n) := by
  choose g hg using fun i => encode _ (h i)
  have hi (x : H) : (fun i => f i x) =
      (fun i => f i (Function.invFun (g i) (g i x))) := by
    funext i
    exact hg i _ _ (Function.invFun_eq (Set.mem_range_self x)).symm
  refine (values_from (fun y : Fin m → Fin (2^n) => fun i => f i (Function.invFun (g i) (y i)))
    (fun x => ⟨fun i => g i x,hi x⟩)).trans_eq ?_
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← pow_mul,mul_comm]

lemma pack_regular [Fintype H] [AddCommGroup H] [AddCommGroup V] (f : Fin m → H → V)
    (h : ∀ i, Regular n (f i)) : Regular (m*n) (fun x i => f i x) :=
  pack_tags (fun i => defect (f i)) h

lemma freeze_finite [Fintype H] [Nonempty H] [Fintype X]
    (hc : Fintype.card X ≤ 2^l) {P : H → Prop} (hp : eps n ≤ pr P) (f : H → X) :
    ∃ x, eps (n+l) ≤ pr (fun a => P a ∧ f a = x) := by
  obtain ⟨g,hg⟩ := encode_type f hc
  obtain ⟨i,hi⟩ := Return.pigeon P g hp
  obtain ⟨a,_,ha⟩ := Cube.pr_exists ((eps_pos _).trans_le hi)
  exact ⟨f a,hi.trans (pr_mono (fun y hy => ⟨hy.1,hg y a (hy.2.trans ha.symm)⟩))⟩

lemma freeze_partner [Fintype H] [AddCommGroup H] (E : (Fin m → H) → Prop)
    (hE : 9/10 ≤ pr E) (key : H → H → Fin (2^n)) :
    ∃ s : Fin m → H, ∃ i : Fin m → Fin (2^n),
      eps (1+m*n) ≤ pr (fun a => E (fun j => s j-a) ∧ (fun j => key a (s j-a)) = i) := by
  let P (s : Fin m → H) (a : H) := E (fun j => s j-a)
  have hh : eps 1 ≤ pr (fun z : (Fin m → H) × H => P z.1 z.2) := by
    rw [Cube.pr_pair_rev P]
    apply Law.le_avg
    intro a _
    exact (show eps 1 ≤ 9/10 by norm_num [eps]).trans (hE.trans_eq
      (Cube.pr_shift_sub E (fun _ => a)).symm)
  obtain ⟨s,hs⟩ := Ordered.choose_fibre hh
  exact ⟨s,freeze_finite (by rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    ← pow_mul,mul_comm]) hs (fun a j => key a (s j-a))⟩

def columns (f : Vec n →ₗ[ℝ] ℝ) : Vec n := fun i => f (Pi.single i 1)

def Covered [NeZero p] {F : ZMod p → ZMod p → ℝ} (M : Private n F)
    (l e : ℕ) (U : Vec d) (b : Fin m → ZMod p) :=
  ∀ v, (∀ j, IBox l (columns (M.U (b j))) v) → IBox e U v

lemma first_capacity (hc : RealCapacity b) (A : ℕ) (ha : 1 ≤ A) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∀ {p n l : ℕ} [NeZero p],
    n ≤ A*t^b → l ≤ A*t^b → ∀ {F : ZMod p → ZMod p → ℝ} (M : Private n F),
    ∃ d ≤ C*t^(b+1), ∃ U : Vec d,
      9/10 ≤ pr (fun y : Fin (1+8*b) → ZMod p => Covered M l (C*t^b) U y) := by
  obtain ⟨C,hC,h⟩ := hc A ha
  refine ⟨C,hC,?_⟩
  intro t ht p n l _ hn hl F M
  obtain ⟨d,U,hd,hu⟩ := h t ht hn (Nat.zero_le _) (fun a => columns (M.U a))
    (fun _ : Fin 0 => (0:ℝ))
  refine ⟨d,hd,U,hu.trans (pr_mono ?_)⟩
  intro y hy v hv
  exact hy v fun j => ⟨v,0,(hv j).mono hl,Denom.Exact.IBox.zero _ _,(add_zero v).symm⟩

variable [NeZero p] {F : ZMod p → ZMod p → ℝ}

def stack (P : Palette n F) (s : Fin m → ZMod p) (i : Fin m → Fin (2^n)) :=
  fun x j => (F (s j) + P.P (i j)) x

lemma stack_regular (P : Palette n F) (s : Fin m → ZMod p) (i : Fin m → Fin (2^n)) :
    Regular (m*(n+n)) (stack P s i) := by
  refine pack_regular (fun j => F (s j) + P.P (i j)) ?_
  intro j
  exact GraphLift.ordered_regular.mpr
    ((GraphLift.ordered_regular.mp (P.reg _)).add (GraphLift.ordered_regular.mp (P.regular _)))

def discrepancy (P : Palette n F) (a b : ZMod p) :=
  F a + F b - F (a+b) - P.P (P.key a b)

lemma choose_tag (P : Palette n F) (M : Private j F) (s : Fin m → ZMod p)
    (a : ZMod p) (v : ZMod p → V) (hv : (Cube.values v).card ≤ 2^l)
    (hc : l + m*j + m*n ≤ C) :
    ∃ tag : ZMod p → Fin (2^C), ∀ x y, tag x = tag y →
      v x = v y ∧ ∀ i, M.tag (s i-a) x = M.tag (s i-a) y ∧
        discrepancy P a (s i-a) x = discrepancy P a (s i-a) y := by
  obtain ⟨g,hg⟩ := encode v hv
  obtain ⟨u,hu⟩ := encode _ (pack_tags (fun i => M.tag (s i-a)) (fun _ => M.small _))
  obtain ⟨w,hw⟩ := encode _ (pack_tags (fun i => discrepancy P a (s i-a)) (fun _ => P.small _ _))
  obtain ⟨t,ht⟩ := encode_type (fun x => ((g x,u x),w x)) (n := C)
    (by simp only [Fintype.card_prod,Fintype.card_fin,← pow_add];exact power_mono hc)
  refine ⟨t,fun x y h => ?_⟩
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (ht x y h)
  obtain ⟨h₃,h₄⟩ := Prod.mk.inj h₁
  exact ⟨hg _ _ h₃,fun i => ⟨congrFun (hu _ _ h₄) i,congrFun (hw _ _ h₂) i⟩⟩

#print axioms freeze_partner
#print axioms choose_tag
end PairProof
end Cyclic.Orders.NearFour
end
