import OrdersPartnersExactFourBox

noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Fresh
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open scoped Pointwise Real
open U3Network Denom.Exact
open Cube (len)
variable {p d R h a n m : ℕ} {G : Type} [AddCommGroup G] [Fintype G]

lemma opp_supported {P : Fin d → G} {Z : Law G} (hz : Supported Z (Mask.box P R)) :
    Supported Z.opp (Mask.box P R) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := (Z.map_support (-·) x).mp hx
  obtain ⟨z,hz,rfl⟩ := hz y hy
  exact ⟨-z,fun i => by simpa using hz i,by simp [ev]⟩

lemma conv_supported {P : Fin d → G} {X Y : Law G}
    (hx : Supported X (Mask.box P R)) (hy : Supported Y (Mask.box P h)) :
    Supported (X.conv Y) (Mask.box P (R+h)) :=
  Mask.support_conv hx hy (fun _ _ => (Mask.add_box P).2.2)

lemma copies_supported {P : Fin d → G} {Z : Law G} (hz : Supported Z (Mask.box P R))
    (m : ℕ) : Supported (copies Z m) (Mask.box P (m*R)) := by
  induction m with
  | zero =>
    rw [copies,zero_mul]
    exact Mask.support_zero ((Mask.add_box P).1 _)
  | succ m ih =>
    rw [copies,Nat.succ_mul]
    exact conv_supported ih hz

lemma grow (P : Fin d → G) (R : ℕ) (m : ℕ) (hm : 1 ≤ m) :
    let Z := paint P R
    (copies (Z.dif Z) m).H ≤ Z.H + d*Real.log (2*(m:ℝ)) := by
  intro Z
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 1 m,copies,Law.dif]
  let W := (copies (Z.conv Z.opp) m).conv Z.opp
  have he : (copies (Z.conv Z.opp) m).conv (Z.conv Z.opp) = Z.conv W := by
    rw [← Law.conv_assoc, Law.conv_comm _ Z, Law.conv_assoc]
  have hz := paint_small P R
  have hh := opp_supported hz
  have hw : Supported W (Mask.box P (m*(R+R)+R)) :=
    conv_supported (copies_supported (conv_supported hz hh) m) hh
  rw [he,← sub_le_iff_le_add']
  refine (entropy_shift P W R hw).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
  push_cast
  apply Real.log_le_log (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

def width (a n d : ℕ) := 16 * (d+1) * 2^(a*n)

lemma small_shift (a n d : ℕ) (P : Fin d → G) (X : Law G)
    (hx : Supported X (Mask.box P (2^(a*n)))) :
    (paint P (width a n d)).cost X ≤ 1 := by
  refine (entropy_shift P X _ hx).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity))
    (Nat.cast_nonneg _))
  unfold width
  push_cast
  rw [mul_sub,sub_le_iff_le_add,mul_one,← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith only [Nat.cast_nonneg (α:=ℝ) d, show 0 ≤ (2:ℝ)^(a*n) by positivity,
    show 0 ≤ (d:ℝ)*2^(a*n) by positivity,show 0 ≤ (d:ℝ)^2*2^(a*n) by positivity]

def rate (a : ℕ) := a+a+10

lemma width_bound (_ha : 1 ≤ a) (hn : 2 ≤ n) (hd : d ≤ a*n^2) :
    2*width a n d+1 ≤ 2^(rate a*n) := by
  have hf : a*n^2 ≤ 2^(a*n+2*n) := by
    rw [pow_add,Nat.mul_comm 2 n,pow_mul 2 n 2]
    exact Nat.mul_le_mul ((Nat.le_mul_of_pos_right a (by omega : 0<n)).trans
      Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  have hg : d+1 ≤ 2^(a*n+2*n+1) := by
    rw [pow_succ,mul_two]
    exact Nat.add_le_add (hd.trans hf) Nat.one_le_two_pow
  have hr : 1 ≤ width a n d := by unfold width; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc
    _ ≤ 4*width a n d := by omega
    _ ≤ 4*(16*2^(a*n+2*n+1)*2^(a*n)) := by unfold width; gcongr
    _ = 2^(2+(4+(a*n+2*n+1)+a*n)) := by simp only [pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold rate; rw [add_mul,add_mul];omega)

lemma one (ha : 1 ≤ a) (hn : 2 ≤ n) (hd : d ≤ a*n^2) (P : Fin d → G) :
    (paint P (width a n d)).H ≤ ↑(rate a*n*d) := by
  refine (paint_entropy _ _).trans ?_
  have hw : (2:ℝ)*width a n d + 1 ≤ 2^(rate a*n) := by
    exact_mod_cast width_bound ha hn hd
  have hl := Real.log_le_log (by positivity) hw
  rw [Real.log_pow] at hl
  rw [Nat.cast_mul,mul_comm _ (d:ℝ)]
  exact mul_le_mul_of_nonneg_left (hl.trans (mul_le_of_le_one_right (by positivity) (by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))) (Nat.cast_nonneg _)

#print axioms grow
#print axioms small_shift
#print axioms one

end Cyclic.Orders.NearFour.Exact.Fresh
end
