import SharpControlQuotKernel

/-!
# Rational charts for noninjective sparse factors

A passive polynomial section need only recover the displayed passive
coordinates. Its values in the discarded directions can be arbitrary.
Dilation clears the denominators while keeping the same real kernel.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord Sparse Finset
open scoped Matrix
set_option autoImplicit false
variable {d r : ℕ} {ι κ : Type} [Fintype κ] [DecidableEq ι]
  {G : Model d} {τ : ι} {C : ι → Matrix κ κ ℚ}

structure QuotChart (G : Model d) (r : ℕ) {ι κ : Type} [Fintype κ] [DecidableEq ι]
    (τ : ι) (C : ι → Matrix κ κ ℚ) where
  a : Vec d → Vec r
  x : Vec d → κ → ℝ
  v : Vec d → ι → ℝ
  sec : Vec r →ₗ[ℝ] Vec d
  a_deg : ∀ i, Weighted G.w 1 (fun g => a g i)
  x_deg : ∀ i, Weighted G.w 1 (fun g => x g i)
  v_deg : ∀ i, Weighted G.w (Shift.centerWt τ i) (fun g => v g i)
  a_sec : ∀ u, a (sec u) = u
  x_sec : ∀ u, x (sec u) = 0
  rational : ∀ i, RatVec (sec (axis i 1))
  passive : ∀ g h, a g = 0 → a h = 0 → ∀ i,
    v (G.mul g h) i = v g i + v h i + rationalBil (C i) (x g) (x h)
  normal : ∀ g, a g = 0 → x g = 0 → v g = 0 → ∀ u,
    v (G.mul (G.inv (sec u)) (G.mul g (sec u))) = 0

namespace QuotChart
variable (S : QuotChart G r τ C)

def Kernel (g : Vec d) : Prop := S.a g = 0 ∧ S.x g = 0 ∧ S.v g = 0

def Invariant (F : Vec d → ℂ) : Prop :=
  ∀ x k, S.Kernel k → F (G.mul x k) = F x

def Representatives : Prop :=
  ∃ P : Vec d → Vec d, (∀ j, Generated S.x S.v (fun g => P g j)) ∧
    ∀ g, S.a g = 0 → S.a (P g) = 0 ∧ S.x (P g) = S.x g ∧ S.v (P g) = S.v g

lemma Representatives.clear {S : QuotChart G r τ C} (h : S.Representatives) :
    ∃ q : ℕ, 0 < q ∧ ∀ g, S.a g = 0 → (∀ j, Multiple q (S.x g j)) →
      (∀ i, Multiple q (S.v g i)) →
      ∃ y, integral y ∧ S.a y = 0 ∧ S.x y = S.x g ∧ S.v y = S.v g := by
  obtain ⟨P,hp,he⟩ := h
  choose m hm hmi using fun j => (hp j).clear 1 (by decide)
  refine ⟨∏ i, m i,prod_pos (fun i _ => hm i),fun g ha hx hv => ⟨P g,?_,he g ha⟩⟩
  intro j
  have hd := dvd_prod_of_mem m (mem_univ j)
  exact (hmi j g (fun i => (hx i).weaken hd) (fun i => (hv i).weaken hd)).whole

lemma scaled_zero {α : Type} (y : α → ℝ) {n : ℕ} (hn : 0 < n) :
    (fun i => y i / (n:ℝ)) = (0 : α → ℝ) ↔ y = 0 := by
  constructor
  · intro h
    funext i
    exact (div_eq_zero_iff.mp (congrFun h i)).resolve_right (Nat.cast_ne_zero.mpr hn.ne')
  rintro rfl
  funext i; exact zero_div _

theorem adjust (hl : S.Representatives) :
    ∃ (T : QuotSplit G r τ C) (m q : ℕ), 0 < m ∧ 0 < q ∧
      (∀ u, T.sec u = S.sec ((m:ℝ) • u)) ∧
      (∀ g i, T.a g i = S.a g i / m) ∧ (∀ g j, T.x g j = S.x g j / q) ∧
      (∀ g i, T.v g i = S.v g i / ↑(q^2:ℕ)) ∧ ∀ g, T.Kernel g ↔ S.Kernel g := by
  obtain ⟨m,hm,hs⟩ := section_dilation S.sec S.rational
  obtain ⟨q,hq,hd⟩ := hl.clear
  have hm' : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let A : Vec d → Vec r := fun g i => S.a g i / m
  let X := fun g j => S.x g j / (q:ℝ)
  let V := fun g i => S.v g i / ↑(q^2:ℕ)
  let σ := S.sec.comp ((m:ℝ) • LinearMap.id)
  have hσ (u) : σ u = S.sec ((m:ℝ) • u) := rfl
  have hA (u) : A (σ u) = u := by
    ext i
    simp only [A,hσ,S.a_sec,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ hm']
  have ha (g) (hg : A g = 0) : S.a g = 0 := by
    ext i
    have hgi : S.a g i / m = 0 := congrFun hg i
    exact (div_eq_zero_iff.mp hgi).resolve_right hm'
  have hp (g h) (hg : A g = 0) (hh : A h = 0) (i : ι) :
      V (G.mul g h) i = V g i + V h i + rationalBil (C i) (X g) (X h) := by
    simp only [V,X,S.passive g h (ha g hg) (ha h hh),bil_div,add_div]
  have hv (g) : V g = 0 ↔ S.v g = 0 := scaled_zero _ (pow_pos hq 2)
  have hx (g) : X g = 0 ↔ S.x g = 0 := scaled_zero _ hq
  have hn (g) (hag : A g = 0) (hxg : X g = 0) (hvg : V g = 0) (u) :
      V (G.mul (G.inv (σ u)) (G.mul g (σ u))) = 0 :=
    (hv _).mpr (S.normal g (ha g hag) ((hx _).mp hxg) ((hv _).mp hvg) _)
  have hdet (g) (hg : A g = 0) (hx' : ∀ j, Whole (X g j)) (hv' : ∀ i, Whole (V g i)) :
      ∃ y, integral y ∧ A y = 0 ∧ X y = X g ∧ V y = V g := by
    obtain ⟨y,hy,h₁,h₂,h₃⟩ := hd g (ha g hg) (fun j => multiple_of_div hq (hx' j))
      (fun i => (multiple_of_div (pow_pos hq 2) (hv' i)).weaken (dvd_pow_self _ (by decide)))
    exact ⟨y,hy,(scaled_zero _ hm).mpr h₁,by simp only [X,h₂],by simp only [V,h₃]⟩
  let T : QuotSplit G r τ C :=
    ⟨A,X,V,σ,fun i => (S.a_deg i).divide m,fun i => (S.x_deg i).divide q,
      fun i => (S.v_deg i).divide (q^2),hA,fun u => by
        ext i; simp only [X,hσ,S.x_sec,Pi.zero_apply,zero_div],hs,hp,hn,hdet⟩
  refine ⟨T,m,q,hm,hq,hσ,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun g => ?_⟩
  exact and_congr (scaled_zero _ hm) (and_congr (hx g) (hv g))

variable [Fintype ι] {s : Source} {L : ℝ} {D : ℕ}

theorem cover_rank (T : QuotChart s.G r τ C) (hl : T.Representatives)
    (hF : s.G.Decoder 1 L s.F) (hL : 0 ≤ L)
    (hi : T.Invariant s.F) (hd : Shift.dim κ (fun i => (C i - (C i)ᵀ).rank) r ≤ D) :
    s.Cover D := by
  obtain ⟨U,_,_,_,_,_,_,_,_,hker⟩ := T.adjust hl
  exact U.cover_rank hF hL (fun x k h => hi x k ((hker k).mp h)) hd

#print axioms Representatives.clear
#print axioms adjust
#print axioms cover_rank
end QuotChart
end Cyclic.Sharp.Transfer
