import SharpControlGeometry

/-!
# Rational generators suffice for the finite cover

Raise a rational point to clear the next layer of coordinates. Once
all lower layers are integral, every nonlinear contribution at the
current layer is integral by the defining lattice property.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord Coord.Resolution Finset
set_option autoImplicit false
variable {d e : ℕ} {G : Model d} {J : Model e} {φ : Vec d → Vec e}
  {k : ℕ} {x y : Vec d}

def RatVec (x : Vec d) : Prop := ∀ i, ∃ q : ℚ, x i = q

lemma rat_mul (G : Model d) (hx : RatVec x) (hy : RatVec y) : RatVec (G.mul x y) := by
  have aux {l f} (hf : Cross G.w l f) : ∃ q : ℚ, f x y = q := by
    induction hf with
    | zero => exact ⟨0,by simp⟩
    | pair i j =>
      obtain ⟨a,ha⟩ := hx i
      obtain ⟨b,hb⟩ := hy j
      exact ⟨a*b,by simp [ha,hb]⟩
    | left i _ ih =>
      obtain ⟨a,ha⟩ := hx i
      obtain ⟨b,hb⟩ := ih
      exact ⟨a*b,by simp [ha,hb]⟩
    | right i _ ih =>
      obtain ⟨a,ha⟩ := hy i
      obtain ⟨b,hb⟩ := ih
      exact ⟨a*b,by simp [ha,hb]⟩
    | scale r _ ih =>
      obtain ⟨a,ha⟩ := ih
      exact ⟨r*a,by simp [ha]⟩
    | add _ _ ih ig =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨b,hb⟩ := ig
      exact ⟨a+b,by simp [ha,hb]⟩
    | mono _ _ ih => exact ih
  intro i
  obtain ⟨a,ha⟩ := hx i
  obtain ⟨b,hb⟩ := hy i
  obtain ⟨c,hc⟩ := aux (G.law i)
  exact ⟨c + (a+b),by push_cast;rw [← ha,← hb];exact sub_eq_iff_eq_add.mp hc⟩

lemma rat_pow (G : Model d) (hx : RatVec x) (n : ℕ) : RatVec (G.pow x n) := by
  induction n with
  | zero => exact fun _ => ⟨0,by simp⟩
  | succ n ih => exact rat_mul G ih hx

lemma RatVec.clear (hx : RatVec x) : ∃ n : ℕ, 0 < n ∧ ∀ i, IsZ (n*x i) := by
  choose q hq using hx
  refine ⟨∏ i, (q i).den,prod_pos (fun i _ => (q i).den_pos),fun i => ?_⟩
  obtain ⟨m,hm⟩ := dvd_prod_of_mem (fun j => (q j).den) (mem_univ i)
  have hne := Nat.cast_ne_zero (R := ℝ) |>.mpr (q i).den_nz
  refine ⟨(m:ℤ)*(q i).num,?_⟩
  rw [hm,hq,Rat.cast_def,Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
  field_simp

def Low (G : Model d) (k : ℕ) (x : Vec d) := ∀ i, G.w i < k → IsZ (x i)

lemma Low.below_int (hx : Low G k x) : integral (below G x k) := by
  intro i
  by_cases h : G.w i < k
  · rw [below,if_pos h];exact hx i h
  rw [below,if_neg h];exact IsZ.zero

lemma Low.error (hx : Low G k x) (hy : Low G k y) {i : Fin d} (hi : G.w i ≤ k) :
    IsZ (G.mul x y i - (x i + y i)) := by
  have he := G.cross_congr (G.law i) (x := x) (x' := below G x k)
    (y := y) (y' := below G y k) (fun _ h => (if_pos (h.trans_le hi)).symm)
    (fun _ h => (if_pos (h.trans_le hi)).symm)
  rw [he]
  exact IsZ.sub (G.mul_integral hx.below_int hy.below_int i)
    (IsZ.add (hx.below_int i) (hy.below_int i))

lemma Low.pow_error (hx : Low G k x) (n : ℕ) :
    ∀ i, G.w i ≤ k → IsZ (G.pow x n i - n*x i) := by
  induction n with
  | zero => intro i _;simpa using IsZ.zero
  | succ n ih =>
    have hh : Low G k (G.pow x n) := by
      intro i hi
      have hni : IsZ (n:ℝ) := ⟨n,by simp⟩
      simpa only [sub_add_cancel] using (ih i hi.le).add (hni.mul (hx i hi))
    intro i hi
    rw [G.pow_succ,Nat.cast_succ]
    have he := (hh.error hx hi).add (ih i hi)
    convert he using 1
    ring

lemma Low.advance (hx : Low G k x) (h : RatVec x) :
    ∃ n : ℕ, 0 < n ∧ Low G (k+1) (G.pow x n) := by
  obtain ⟨n,hn,he⟩ := h.clear
  refine ⟨n,hn,fun i hi => ?_⟩
  simpa only [sub_add_cancel] using (hx.pow_error n i (by omega)).add (he i)

theorem integral_power (G : Model d) (h : RatVec x) :
    ∃ n : ℕ, 0 < n ∧ integral (G.pow x n) := by
  have aux (k : ℕ) : ∃ n : ℕ, 0 < n ∧ Low G k (G.pow x n) := by
    induction k with
    | zero => exact ⟨1,by decide,fun i hi => by omega⟩
    | succ k ih =>
      obtain ⟨m,hm,hv⟩ := ih
      obtain ⟨n,hn,h'⟩ := hv.advance (rat_pow G h m)
      exact ⟨m*n,Nat.mul_pos hm hn,by rwa [G.pow_mul]⟩
  obtain ⟨n,hn,he⟩ := aux 4
  exact ⟨n,hn,fun i => he i (Nat.lt_succ_of_le (G.degree i))⟩

lemma Filtered.scaledAxes (h : Filtered G J φ)
    (hq : ∀ i, RatVec (φ (axis i 1))) : ScaledAxes φ := by
  intro i
  obtain ⟨m,hm,he⟩ := integral_power J (hq i)
  have hp (n : ℕ) : G.pow (axis i 1) n = axis i n := by
    induction n with
    | zero => ext; simp [axis]
    | succ n ih => rw [G.pow_succ,ih,G.mul_axis,Nat.cast_succ]
  rw [← h.pow,hp] at he
  exact ⟨m,hm,he⟩

theorem Source.cover_of_rational {s : Source} {L : ℝ} {D : ℕ}
    (hF : s.G.Decoder 1 L s.F) (hL : 0 ≤ L)
    (he : e ≤ D) (hr : J.Rationality 2) (hp : J.PresentationHeight 2)
    {ψ : Vec s.d → Vec e} (hψ : Filtered s.G J ψ) (hc : Continuous ψ)
    (hd : ∀ x, integral (ψ x) → integral x) (hq : ∀ i, RatVec (ψ (axis i 1))) :
    s.Cover D :=
  Source.cover_of_embedding hF hL he hr hp hψ hc hd (hψ.scaledAxes hq)

#print axioms integral_power
#print axioms Filtered.scaledAxes
#print axioms Source.cover_of_rational
end Cyclic.Sharp.Transfer
