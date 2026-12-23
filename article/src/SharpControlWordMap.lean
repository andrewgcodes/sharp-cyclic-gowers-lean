import SharpControlWords

/-! Substitution of group products, exponential coordinates and lattice
linear maps into weighted polynomials. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord
set_option autoImplicit false
variable {d e : ℕ} {w : Fin d → ℕ} {G : Model e}
  {p q : Vec d → Vec d → Vec e}

def WMap (w : Fin d → ℕ) (G : Model e) (p : Vec d → Vec d → Vec e) :=
  ∀ i, Word w (G.w i) (fun x y => p x y i)

namespace WMap
lemma zero : WMap w G (fun _ _ => 0) := fun _ => Word.zero
lemma fst : WMap G.w G (fun x _ => x) := Word.fst
lemma snd : WMap G.w G (fun _ y => y) := Word.snd

lemma add (hp : WMap w G p) (hq : WMap w G q) :
    WMap w G (fun x y => p x y + q x y) := fun i => (hp i).add (hq i)
lemma sub (hp : WMap w G p) (hq : WMap w G q) :
    WMap w G (fun x y => p x y - q x y) := fun i => (hp i).sub (hq i)
lemma prod (hp : WMap w G p) (hq : WMap w G q) :
    WMap w G (fun x y => G.mul (p x y) (q x y)) := by
  intro i
  simpa only [sub_add_cancel] using
    (Word.apply_cross (G.law i) (x := p) (y := q) hp hq).add ((hp i).add (hq i))

lemma pow (hp : WMap w G p) (n : ℕ) :
    WMap w G (fun x y => G.pow (p x y) n) := by
  induction n with
  | zero => exact zero
  | succ n ih => exact ih.prod hp

lemma log (hp : WMap w G p) : WMap w G (fun x y => G.log (p x y)) := by
  intro i
  simp only [Model.log,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  simpa only [Rat.cast_ofNat,Rat.cast_one,Rat.cast_div] using
    (((hp i).scale 3).sub ((hp.pow 2 i).scale (3/2))).add ((hp.pow 3 i).scale (1/3))

lemma exp (hp : WMap w G p) : WMap w G (fun x y => G.exp (p x y)) := by
  suffices ∀ n, WMap w G (fun x y => G.liftLog (p x y) n) from this 4
  intro n
  induction n with
  | zero => exact zero
  | succ n ih => exact ih.add (hp.sub ih.log)

lemma log_rat {x : Vec e} (G : Model e) (hx : integral x) (i : Fin e) :
    ∃ q : ℚ, G.log x i = q := by
  obtain ⟨a,ha⟩ := hx i
  obtain ⟨b,hb⟩ := G.pow_integral hx 2 i
  obtain ⟨c,hc⟩ := G.pow_integral hx 3 i
  exact ⟨3*a-3/2*b+1/3*c,by simp [Model.log,ha,hb,hc]⟩

lemma realPower (hp : WMap w G p) {i : Fin e} {x : Vec e}
    (hx : integral x) (hl : G.level (G.w i) x) :
    WMap w G (fun a b => G.exp (p a b i • G.log x)) := by
  apply exp
  intro j
  simp only [Pi.smul_apply,smul_eq_mul]
  by_cases h : G.w i ≤ G.w j
  · obtain ⟨q,hq⟩ := log_rat G hx j
    simpa only [hq,mul_comm (q:ℝ)] using ((hp i).mono h).scale q
  have he := G.log_diff (x := x) (y := 0) hl j (by omega)
  have hz : G.log x j = 0 := by simpa [hl j (by omega)] using he
  simp only [hz,mul_zero]
  exact Word.zero

end WMap

lemma expand_axis (x : Vec e) : x = ∑ i, x i • axis i 1 := by
  funext j;simp [Finset.sum_apply,axis,mul_ite]

lemma lin_formula (A : Vec e →ₗ[ℝ] Vec e) (x : Vec e) (j : Fin e) :
    A x j = ∑ i, x i * A (axis i 1) j := by
  conv => lhs;rw [expand_axis x,map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

def Block (G : Model e) (A : Vec e →ₗ[ℝ] Vec e) :=
  (∀ x, integral x → integral (A x)) ∧
    ∀ i j, G.w j ≠ G.w i → A (axis i 1) j = 0

namespace Block
variable {A : Vec e →ₗ[ℝ] Vec e}

lemma agree (h : Block G A) {x y : Vec e} {k : ℕ} (he : G.Agree k x y) :
    G.Agree k (A x) (A y) := by
  intro j hj
  rw [lin_formula,lin_formula A y]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hn : G.w j = G.w i
  · rw [he i (by omega)]
  rw [h.2 i j hn,mul_zero,mul_zero]

lemma level (h : Block G A) {x : Vec e} {k : ℕ} (he : G.level k x) :
    G.level k (A x) := by
  have ht := h.agree (x := x) (y := 0) he
  rw [map_zero] at ht
  exact ht

lemma word (h : Block G A) (hp : WMap w G p) : WMap w G (fun x y => A (p x y)) := by
  intro j
  simp only [lin_formula A (p _ _) j]
  apply Word.sum (F := fun i x y => p x y i * A (axis i 1) j)
  intro i _
  by_cases ht : G.w j = G.w i
  · obtain ⟨a,ha⟩ := h.1 _ (by simpa using axis_int i 1) j
    simpa only [ha,Rat.cast_intCast,ht,mul_comm (a:ℝ)] using (hp i).scale a
  simp only [h.2 i j ht,mul_zero]
  exact Word.zero
end Block

#print axioms WMap.realPower
#print axioms Block.word
end Cyclic.Sharp.Balance
