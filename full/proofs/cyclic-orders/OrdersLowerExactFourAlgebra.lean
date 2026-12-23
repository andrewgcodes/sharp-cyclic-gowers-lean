import OrdersLowerExactFourDefs
import OrdersPeel

/-! Rational approximation of the skew. Subtracting two good labels
and dividing by the integer gap costs at most the product of their
denominators times the length of the grid. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.HallProof
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m r Q M : ℕ} {δ δ' R S : ℝ}
  {γ : Fin m → ZMod p} {χ : Fin r → ZMod p}

abbrev Bil (m : ℕ) := Vec m →ₗ[ℝ] Vec m →ₗ[ℝ] ℝ

def slice (T : Tri m) (z : Vec m) : Bil m := LinearMap.mk₂ ℝ
  (fun l x => T l x z)
  (by intros; simp only [map_add,LinearMap.add_apply])
  (by intros; simp only [map_smul,LinearMap.smul_apply])
  (by intros; simp only [map_add,LinearMap.add_apply])
  (by intros; simp only [map_smul,LinearMap.smul_apply])

@[simp] lemma slice_apply (T : Tri m) (z l x : Vec m) : slice T z l x = T l x z := rfl

def anti {V : Type} [AddCommGroup V] [Module ℝ V] (T : Cubic.Form V) : Cubic.Form V :=
  LinearMap.mk₂ ℝ (fun x y => T x y - T y x)
    (by intro x y z; simp only [map_add,LinearMap.add_apply]; abel)
    (by intro c x y; simp only [map_smul,LinearMap.smul_apply,smul_sub])
    (by intro x y z; simp only [map_add,LinearMap.add_apply]; abel)
    (by intro c x y; simp only [map_smul,LinearMap.smul_apply,smul_sub])

def omega (T : Tri m) : Tri m := anti T

@[simp] lemma omega_apply (T : Tri m) (l x z : Vec m) :
    omega T l x z = Cubic.skew T l x z := rfl

def RatAt (Q : ℕ) (δ x : ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ ∃ a : ℤ, |x - a / (q:ℝ)| ≤ δ

def Trial (γ : Fin m → ZMod p) (χ : Fin r → ZMod p) (T : Tri m)
    (Q : ℕ) (R S δ : ℝ) (z : Vec m) : Prop :=
  ∀ l x, smallActive γ χ R l → smallActive γ χ S x → RatAt Q δ (Cubic.skew T l x z)

lemma RatAt.mono {x : ℝ} (h : RatAt Q δ x) (hQ : Q ≤ M) (hd : δ ≤ δ') :
    RatAt M δ' x := by
  obtain ⟨q,hq,hq',a,ha⟩ := h
  exact ⟨q,hq,hq'.trans hQ,a,ha.trans hd⟩

lemma RatAt.gap {x y z : ℝ} {j : ℕ}
    (hx : RatAt Q δ x) (hy : RatAt Q δ y) (hj : 0 < j) (hM : j ≤ M)
    (he : x-y = j*z) : RatAt (M*Q^2) (2*δ) z := by
  obtain ⟨q,hq,hq',a,ha⟩ := hx
  obtain ⟨p,hp,hp',b,hb⟩ := hy
  refine ⟨j*(q*p),by positivity, Nat.mul_le_mul hM (by rw [sq]; exact Nat.mul_le_mul hq' hp'),
    a*p-b*q,?_⟩
  have ee : z - ((↑(a*(p:ℤ)-b*(q:ℤ)) : ℝ) / (↑(j*(q*p)) : ℝ)) =
      ((x - a/(q:ℝ)) - (y - b/(p:ℝ)))/j := by
    rw [sub_sub_sub_comm,he]
    push_cast
    field_simp
  rw [ee,abs_div,abs_of_pos (by positivity : (0:ℝ) < j)]
  exact (div_le_self (abs_nonneg _) (by exact_mod_cast hj : (1:ℝ) ≤ j)).trans
    ((abs_sub _ _).trans ((add_le_add ha hb).trans_eq (two_mul _).symm))

lemma Trial.gap {T : Tri m} {a b z : Vec m} {j : ℕ}
    (ha : Trial γ χ T Q R S δ a) (hb : Trial γ χ T Q R S δ b)
    (hj : 0 < j) (hM : j ≤ M) (he : a-b = (j:ℝ) • z) :
    Trial γ χ T (M*Q^2) R S (2*δ) z := by
  intro l x hl hx
  apply (ha l x hl hx).gap (hb l x hl hx) hj hM
  change omega T l x a - omega T l x b = j * omega T l x z
  rw [← map_sub,he,map_smul,smul_eq_mul]

lemma small_mono {v : Vec m} (h : smallActive γ χ R v) (hle : R ≤ S) :
    smallActive γ χ S v := by
  obtain ⟨y,hγ,hχ,hv⟩ := h
  exact ⟨y,hγ.mono hle,hχ.mono hle,hv⟩

#print axioms Trial.gap
end Cyclic.Orders.NearFour.Exact.HallProof
end
