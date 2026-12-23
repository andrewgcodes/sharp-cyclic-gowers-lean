import SharpControlSparseDenom
import SharpControlSparse

/-!
# A rational chart before lattice adjustment

Scale the active section by a common denominator and use reciprocal
active coordinates. For the passive coordinates use dilations q and q²
on horizontals and centres respectively. The passive matrices and their
rank bounds are unchanged.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord Sparse
open scoped Matrix
set_option autoImplicit false
variable {d r k : ℕ} {ι κ : Type} [Fintype κ] [DecidableEq ι]
  {G : Model d} {τ : ι} {C : ι → Matrix κ κ ℚ}

lemma Weighted.divide {w : Fin d → ℕ} {f : Vec d → ℝ} (h : Weighted w k f) (m : ℕ) :
    Weighted w k (fun g => f g / m) := by
  simpa only [Rat.cast_inv,Rat.cast_natCast,div_eq_inv_mul] using h.scale (m:ℚ)⁻¹

lemma bil_div (C : Matrix κ κ ℚ) (x y : κ → ℝ) (q : ℕ) :
    rationalBil C (fun i => x i/q) (fun i => y i/q) = rationalBil C x y / ↑(q^2 : ℕ) := by
  simp only [rationalBil,Finset.sum_div,Nat.cast_pow]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

lemma multiple_of_div {z : ℝ} {q : ℕ} (hq : 0 < q) (h : Whole (z/q)) :
    Multiple q z := by
  obtain ⟨m,hm⟩ := h
  exact ⟨m,by rw [mul_comm]; exact (div_eq_iff (Nat.cast_ne_zero.mpr hq.ne')).mp hm⟩

structure RationalChart (G : Model d) (r : ℕ) {ι κ : Type} [Fintype κ] [DecidableEq ι]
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
  inverse : Recovers a x v

namespace RationalChart
variable (S : RationalChart G r τ C)

/-- The only choices in changing lattice are the two positive dilations. -/
theorem adjust :
    ∃ (T : Split G r τ C) (m q : ℕ), 0 < m ∧ 0 < q ∧
      (∀ u, T.sec u = S.sec ((m:ℝ) • u)) ∧
      (∀ g i, T.a g i = S.a g i / m) ∧ (∀ g j, T.x g j = S.x g j / q) ∧
      ∀ g i, T.v g i = S.v g i / ↑(q^2:ℕ) := by
  obtain ⟨m,hm,hs⟩ := section_dilation S.sec S.rational
  obtain ⟨q,hq,hd⟩ := S.inverse.clear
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
  have hdet (g) (hg : A g = 0) (hx : ∀ j, Whole (X g j)) (hv : ∀ i, Whole (V g i)) :
      integral g := by
    apply hd g (ha g hg) (fun j => multiple_of_div hq (hx j))
    exact fun i => (multiple_of_div (pow_pos hq 2) (hv i)).weaken (dvd_pow_self _ (by decide))
  let T : Split G r τ C :=
    ⟨A,X,V,σ,fun i => (S.a_deg i).divide m,fun i => (S.x_deg i).divide q,
      fun i => (S.v_deg i).divide (q^2),hA,fun u => by ext i; simp only [X,hσ,S.x_sec,Pi.zero_apply,zero_div],hs,hp,hdet⟩
  exact ⟨T,m,q,hm,hq,hσ,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

def split : Split G r τ C := S.adjust.choose

variable [Fintype ι] {s : Source} {L : ℝ}

theorem cover_rank (S : RationalChart s.G r τ C) (hF : s.G.Decoder 1 L s.F) (hL : 0 ≤ L) :
    s.Cover (Shift.dim κ (fun i => (C i - (C i)ᵀ).rank) r) :=
  S.split.cover_rank hF hL

#print axioms adjust
#print axioms cover_rank
end RationalChart
end Cyclic.Sharp.Transfer
