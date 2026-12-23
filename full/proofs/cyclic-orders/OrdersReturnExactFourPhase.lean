import OrdersReturnExactFourDefs
import OrdersFibreNearFourDefs

/-! All sums of coefficient differences on one common cell are nearly
constant modulo one. Flooring the real coefficients adds at most a
single copy of the lift variation per visible coordinate. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
namespace RowProof
variable {n m d L l t A p r : ℕ} {X I V : Type}

open Gowers
variable {Y : ZMod p → Vec r} {χ : Fin r → ZMod p} {S : ZMod p → Prop}
  {δ ρ : ℝ} {u v : Vec r}

def dot (u y : Vec r) := ∑ j, u j * y j

def Flat (Y : ZMod p → Vec r) (S : ZMod p → Prop) (δ : ℝ) (u : Vec r) :=
  ∀ x, S x → ∀ y, S y → ∃ z : ℤ, |dot u (Y x) - dot u (Y y) - z| ≤ δ

lemma Flat.add (hu : Flat Y S δ u) (hv : Flat Y S ρ v) : Flat Y S (δ+ρ) (u+v) := by
  intro x hx y hy
  obtain ⟨i,hi⟩ := hu x hx y hy
  obtain ⟨j,hj⟩ := hv x hx y hy
  have h (z) : dot (u+v) z = dot u z + dot v z := by
    simp only [dot,Pi.add_apply,add_mul,sum_add_distrib]
  refine ⟨i+j,?_⟩
  rw [h,h,Int.cast_add,add_sub_add_comm,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add hi hj)

lemma Flat.sub (hu : Flat Y S δ u) (hv : Flat Y S ρ v) : Flat Y S (δ+ρ) (u-v) := by
  intro x hx y hy
  obtain ⟨i,hi⟩ := hu x hx y hy
  obtain ⟨j,hj⟩ := hv x hx y hy
  have h (z) : dot (u-v) z = dot u z - dot v z := by
    simp only [dot,Pi.sub_apply,sub_mul,sum_sub_distrib]
  refine ⟨i-j,?_⟩
  rw [h,h,Int.cast_sub,sub_sub_sub_comm (dot u (Y x)),sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add hi hj)

lemma flat_coord {a : ℝ} {f : ZMod p → ℝ}
    (h : ∀ x, S x → ∃ m : ℤ, f x - (a + dot u (Y x)) = m)
    (hd : ∀ x, S x → ∀ y, S y → |f x - f y| ≤ δ) : Flat Y S δ u := by
  intro x hx y hy
  obtain ⟨i,hi⟩ := h _ hx
  obtain ⟨j,hj⟩ := h _ hy
  exact ⟨j-i,by rw [Int.cast_sub,← hi,← hj]; convert hd x hx y hy using 2; ring⟩

lemma flat_sum (v : I → Vec r) (h : ∀ i, Flat Y S δ (v i)) (P : Finset I)
    (m : ℕ) (u : Slope χ) (hu : u ∈ sums m (deltas (fun i => slopeMk χ (v i)) P)) :
    ∃ z, slopeMk χ z = u ∧ Flat Y S (m * (δ+δ)) z := by
  induction m generalizing u with
  | zero =>
    rw [sums,zero_nsmul,Set.mem_zero] at hu
    subst u
    refine ⟨0,map_zero _,fun x _ y _ => ⟨0,?_⟩⟩
    simp [dot]
  | succ m ih =>
    rw [sums,succ_nsmul] at hu
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hu
    obtain ⟨z,hz,ht⟩ := ih _ ha
    obtain ⟨i,_,j,_,rfl⟩ := hb
    refine ⟨z + (v i - v j),by rw [map_add,map_sub,hz],?_⟩
    rw [Nat.cast_succ,add_mul,one_mul]
    exact ht.add ((h i).sub (h j))

def rounded (u : Vec r) : Fin r → ℤ := fun i => ⌊u i⌋
def embedInt (z : Fin r → ℤ) : Vec r := fun i => (z i : ℝ)
def freq (χ : Fin r → ZMod p) (z : Fin r → ℤ) := ∑ i, (z i : ZMod p) * χ i

lemma floor_error (u : Vec r) (i : Fin r) : |u i - embedInt (rounded u) i| ≤ 1 :=
  (abs_of_nonneg (Int.fract_nonneg _)).le.trans (Int.fract_lt_one _).le

lemma Flat.floor (hu : Flat Y S δ u)
    (hy : ∀ x, S x → ∀ y, S y → ∀ i, |Y x i - Y y i| ≤ ρ) :
    Flat Y S (δ+r*ρ) (embedInt (rounded u)) := by
  intro x hx y hy'
  obtain ⟨z,hz⟩ := hu x hx y hy'
  let v := embedInt (rounded u)
  have he : |∑ i, (u i - v i)*(Y x i - Y y i)| ≤ r*ρ := by
    apply (abs_sum_le_sum_abs _ _).trans
    refine (sum_le_sum (g := fun _ => ρ) ?_).trans_eq ?_
    · intro i _
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (floor_error u i)).trans (hy _ hx _ hy' i)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine ⟨z,?_⟩
  have h : dot v (Y x) - dot v (Y y) - z =
      dot u (Y x) - dot u (Y y) - z - ∑ i, (u i-v i)*(Y x i-Y y i) := by
    simp only [dot,sub_mul,mul_sub,sum_sub_distrib]
    ring
  rw [h]
  exact (abs_sub _ _).trans (add_le_add hz he)

variable [NeZero p]
lemma character (hY : ∀ i x, ∃ m : ℤ, Y x i = ((χ i*x).val:ℝ)/p + m)
    (z : Fin r → ℤ) (x : ZMod p) :
    e (dot (embedInt z) (Y x)) = chi (freq χ z) x := by
  unfold dot freq
  induction (univ : Finset (Fin r)) using Finset.induction_on with
  | empty => simp [chi,Gowers.e]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,phase_sum,ih]
    obtain ⟨m,hm⟩ := hY i x
    have hh : embedInt z i * Y x i =
        (z i:ℝ)*((χ i*x).val/p:ℝ) + (↑(z i*m):ℝ) := by
      simp only [hm,embedInt,Int.cast_mul,mul_add]
    rw [hh,e_int,phase_integer]
    simp only [chi,add_mul,AddChar.map_add_eq_mul,mul_assoc]

lemma Flat.close (hu : Flat Y S δ (embedInt (rounded u)))
    (hY : ∀ i x, ∃ m : ℤ, Y x i = ((χ i*x).val:ℝ)/p + m) (hd : 8*δ ≤ 1/2) :
    ∀ x, S x → ∀ y, S y →
      ‖chi (freq χ (rounded u)) x - chi (freq χ (rounded u)) y‖ ≤ 1/2 := by
  intro x hx y hy
  obtain ⟨m,hm⟩ := hu x hx y hy
  rw [← character hY,← character hY]
  rw [← e_int (dot (embedInt (rounded u)) (Y y)) m]
  refine (phase_lip _ _).trans ((mul_le_mul_of_nonneg_left ?_ (by norm_num)).trans hd)
  rw [sub_add_eq_sub_sub]
  exact hm

#print axioms flat_sum
#print axioms Flat.close
end RowProof
end Cyclic.Orders.NearFour.Exact
end
