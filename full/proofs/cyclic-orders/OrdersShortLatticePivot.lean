import OrdersShortLatticeDefs

/-! For every tail of the coordinates, projection to its first
coordinate gives an additive cyclic subgroup of the reals. The common
denominator lets us choose the positive generator by well-ordering. -/
noncomputable section
namespace Cyclic.Orders.Nil.LatticeChart
open Finset
open scoped Classical ContDiff
set_option autoImplicit false
variable {d n : ℕ} {G : LogGroup d} {L : Set (Vec d)}
variable {i : Fin d} {x y x' y' : Vec d}

def Before (i : Fin d) (x y : Vec d) := ∀ j, j < i → x j = y j

lemma id_left (G : LogGroup d) (x : Vec d) : G.mul 0 x = x := by
  simpa using G.line x 0 1

lemma id_right (G : LogGroup d) (x : Vec d) : G.mul x 0 = x := by
  simpa using G.line x 1 0

lemma left_inv (G : LogGroup d) (x : Vec d) : G.mul (-x) x = 0 := by
  simpa using G.line x (-1) 1

lemma light {f} (h : Cross G.w n f) (hn : n = 0) (x y : Vec d) : f x y = 0 := by
  induction h with
  | zero => rfl
  | pair i j => have := G.positive i; omega
  | left i _ _ | right i _ _ => have := G.positive i; omega
  | add _ _ ih ig => simp [ih hn,ig hn]
  | scale _ _ ih => simp [ih hn]
  | mono _ _ ih => exact ih (by omega)

lemma cross_same {f} (h : Cross G.w n f) (hn : n ≤ G.w i)
    (hx : Before i x x') (hy : Before i y y') : f x y = f x' y' := by
  have lt (j) (hj : G.w j < G.w i) : j < i := lt_of_not_ge fun he => hj.not_ge (G.sorted he)
  induction h with
  | zero => rfl
  | pair j k =>
    simp only [hx j (lt j (by have := G.positive k; omega)),hy k (lt k (by have := G.positive j; omega))]
  | @left k f j hf ih | @right k f j hf ih =>
    by_cases hz : k = 0
    · simp only [light hf hz,mul_zero]
    first
    | exact congrArg₂ (· * ·) (hx j (lt j (by omega))) (ih (by omega))
    | exact congrArg₂ (· * ·) (hy j (lt j (by omega))) (ih (by omega))
  | add _ _ ih ig => simp only [ih hn,ig hn]
  | scale _ _ ih => simp only [ih hn]
  | mono hb _ ih => exact ih (hb.trans hn)

lemma mul_diff (G : LogGroup d) (hx : Before i x x') (hy : Before i y y') :
    G.mul x y i - G.mul x' y' i = (x i - x' i) + (y i - y' i) := by
  have he := cross_same (G.law i) le_rfl hx hy
  linarith only [he]

lemma mul_before (G : LogGroup d) (hx : Before i x x') (hy : Before i y y') :
    Before i (G.mul x y) (G.mul x' y') := by
  intro j hj
  have he := mul_diff G (i := j) (x := x) (x' := x') (y := y) (y' := y')
    (fun k hk => hx k (hk.trans hj)) (fun k hk => hy k (hk.trans hj))
  rw [hx j hj,hy j hj,sub_self,sub_self,zero_add] at he
  exact sub_eq_zero.mp he

lemma int_multiple (h : Lat G L) (hx : x ∈ L) (z : ℤ) : (z:ℝ) • x ∈ L := by
  have pos (k : ℕ) : (k:ℝ) • x ∈ L := by
    induction k with
    | zero => simpa using h.zero
    | succ k ih =>
      rw [Nat.cast_succ,← G.line,one_smul]
      exact h.mul ih hx
  cases z with
  | ofNat n => simpa using pos n
  | negSucc n =>
    rw [Int.cast_negSucc,neg_smul]
    simpa only [Nat.cast_add,Nat.cast_one] using h.neg (pos (n+1))

lemma lat_rat (h : Lat G L) (hx : x ∈ L) : rationalPoint x := by
  obtain ⟨q,hq,hint⟩ := h.denom
  intro i
  obtain ⟨z,hz⟩ := hint x hx i
  rw [Pi.smul_apply,smul_eq_mul] at hz
  exact ⟨(z:ℚ)/q,by rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,
    eq_div_iff (by positivity),mul_comm,hz]⟩

lemma positive_min (h : Lat G L) (i : Fin d) :
    ∃ y ∈ L, Before i y 0 ∧ 0 < y i ∧ ∀ z ∈ L, Before i z 0 → 0 < z i → y i ≤ z i := by
  obtain ⟨q,hq,hint⟩ := h.denom
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  let P := fun n : ℕ => 0 < n ∧ ∃ y ∈ L, Before i y 0 ∧ (q:ℝ)*y i = n
  obtain ⟨m,hm,hax⟩ := h.axes i
  have hp : ∃ n, P n := by
    refine ⟨q*m,Nat.mul_pos hq hm,axis i (m:ℝ),hax,fun j hj => if_neg hj.ne,?_⟩
    rw [axis_self,Nat.cast_mul]
  obtain ⟨hn,y,hy,hz,he⟩ := Nat.find_spec hp
  have hy' : 0 < y i :=
    pos_of_mul_pos_right (he.symm ▸ Nat.cast_pos.mpr hn : (0:ℝ) < q*y i) hq'.le
  refine ⟨y,hy,hz,hy',?_⟩
  intro z hz hlow hpos
  obtain ⟨a,ha⟩ := hint z hz i
  rw [Pi.smul_apply,smul_eq_mul] at ha
  have ha' : 0 < a := by exact_mod_cast (ha ▸ mul_pos hq' hpos : (0:ℝ) < a)
  have he' : (q:ℝ)*z i = a.toNat := by
    rw [ha,← Int.cast_natCast,Int.toNat_of_nonneg ha'.le]
  have hle := Nat.find_min' hp (show P a.toNat from ⟨by omega,z,hz,hlow,he'⟩)
  apply le_of_mul_le_mul_left _ hq'
  rw [he,he']
  exact Nat.cast_le.mpr hle

lemma tail_generator (h : Lat G L) (i : Fin d) :
    ∃ y ∈ L, Before i y 0 ∧ 0 < y i ∧
      ∀ z ∈ L, Before i z 0 → ∃ n : ℤ, z i = n*y i := by
  obtain ⟨y,hy,h0,hp,hl⟩ := positive_min h i
  refine ⟨y,hy,h0,hp,?_⟩
  intro z hz hz0
  let n := ⌊z i / y i⌋
  have hn : (n:ℝ)*y i ≤ z i := (le_div_iff₀ hp).mp (Int.floor_le _)
  have hu : z i < ((n:ℝ)+1)*y i := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  refine ⟨n,le_antisymm ?_ hn⟩
  by_contra! he
  let b := (-n:ℤ)
  have hb : Before i ((b:ℝ) • y) 0 := by
    intro j hj
    rw [Pi.smul_apply,h0 j hj,Pi.zero_apply,smul_zero]
  have heq : G.mul z ((b:ℝ) • y) i = z i - (n:ℝ)*y i := by
    have hh := mul_diff G hz0 hb
    rw [id_left,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,show (b:ℝ) = -n by simp [b]] at hh
    rw [show (b:ℝ) = -n by simp [b]]
    linarith only [hh]
  have hv := mul_before G hz0 hb
  rw [id_left] at hv
  have hle := hl _ (h.mul hz (int_multiple h hy b)) hv (heq.symm ▸ sub_pos.mpr he)
  rw [heq] at hle
  linarith

#print axioms mul_diff
#print axioms tail_generator
end Cyclic.Orders.Nil.LatticeChart
end
