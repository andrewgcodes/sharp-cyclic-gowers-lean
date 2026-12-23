import OrdersNetworkNearFourAnchorDigits

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {I J : Type} {p r l j a b q n : ℕ} [NeZero p] {Y : ZMod p → Vec r}

namespace AnchorRead.Data
open PairProof
variable {G : GridSplit l j Y} {S : Finset (Fin r → ℤ)} (A : Data G b S)
variable {c : ℕ}

lemma expansion (q : ℕ) {x y} (ht : A.tag x = A.tag y) :
    (q*A.D) • (Y x - Y y) = ∑ i, A.coeff x y i • A.v q i := by
  have he : A.D • (G.T x - G.T y) = ∑ i, (A.z x i - A.z y i) • A.w i := by
    rw [smul_sub,A.formula,A.formula,ht,add_sub_add_left_eq_sub]
    simp only [sub_smul,sum_sub_distrib]
  have hu : A.D • (G.U (G.T x) - G.U (G.T y)) =
      ∑ i, (A.z x i - A.z y i) • G.U (A.w i) := by
    rw [← map_sub,← map_nsmul,he,map_sum]
    exact sum_congr rfl fun i _ => map_zsmul _ _ _
  have hδ : A.D • ((∑ i, G.δ x i • G.β i) - ∑ i, G.δ y i • G.β i) =
      ∑ i, ((A.D:ℤ) * (G.δ x i - G.δ y i)) • G.β i := by
    simp only [mul_smul,natCast_zsmul,sub_smul,smul_sub,smul_sum,sum_sub_distrib]
  rw [G.decomp x,G.decomp y,add_sub_add_comm,mul_smul,smul_add A.D,hu,hδ,smul_add,
    Fin.sum_univ_add]
  simp only [coeff,v,Fin.append_left,Fin.append_right,smul_sum]
  rw [add_comm]
  exact congrArg₂ (· + ·) (sum_congr rfl (fun i _ => smul_comm _ _ _))
    (sum_congr rfl (fun i _ => smul_comm _ _ _))

lemma tests {f : ZMod p → I} {g : ZMod p → J} (hg : Generates G q c f) (hq : q ≤ 2^c)
    (hs : ∀ v ∈ S-S, WordSplit a G.T f g v) (hn : 2*b+a+c+4 ≤ n)
    (i) (t : ℕ) (ht : t ≤ A.M i) : WordSplit n Y f g (t • A.v q i) := by
  cases i using Fin.addCases with
  | left i =>
    rw [v,Fin.append_left]
    rw [M,Fin.append_left] at ht
    exact up (short_split hg g A.pos A.bound i ht) (by omega)
  | right i =>
    rw [v,Fin.append_right]
    rw [M,Fin.append_right] at ht
    obtain ⟨m,hm,u,hu,he⟩ := A.words i
    rw [he]
    have h := collect u (fun l => hs _ (hu l)) hm
    exact up (multiple (real_split hg hq h) ht) (by omega)

include A in
theorem family (hy : Lifts a Y) (hp : 1 ≤ q) (hq : q ≤ 2^c) (hn : 2*b+a+c+4 ≤ n) :
    ∃ F : AxisFamily n Y, ∀ {I J : Type} {f : ZMod p → I} {g : ZMod p → J},
      Generates G q c f → (∀ v ∈ S-S, WordSplit a G.T f g v) →
      ∀ i t, t ≤ F.M i → WordSplit n Y f g (t • F.v i) := by
  obtain ⟨tag,htag⟩ := encode A.tag (A.few.trans (power_mono (show b ≤ n by omega)))
  let F : AxisFamily n Y := {
    m := r+A.s
    size := (Nat.add_le_add hy.size A.size).trans (by omega)
    M := A.M
    pos := A.width_pos
    v := A.v q
    D := q*A.D
    dpos := Nat.mul_pos hp A.pos
    bound := (Nat.mul_le_mul hq A.bound).trans (by rw [← pow_add]; exact power_mono (by omega))
    s := r+A.s
    Z := A.Z
    lift := lift_up (join_lifts hy A.digit_lifts) (by omega)
    B := A.B
    tag := tag
    coeff := fun x y h => ⟨A.coeff x y,A.coeff_le x y,A.coeff_linear x y,A.expansion q (htag x y h)⟩
  }
  exact ⟨F,fun hg hs => A.tests hg hq hs hn⟩

#print axioms expansion
#print axioms family
end AnchorRead.Data

end Cyclic.Orders.NearFour
end
