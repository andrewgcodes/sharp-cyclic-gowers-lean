import OrdersRectExactFourForms
import OrdersRectExactFourLocal
import OrdersOrderedMass

/-! The tested tuple is a single linear readout of the original
values. Its rank therefore does not depend on the number of tests. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset Axis
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false

namespace BothAxes
variable {p r s d t A C E r₁ s₁ r₂ s₂ m n : ℕ} {I : Type}

abbrev Test (t d : ℕ) := Fin d → Fin (2^(t^9))

def weight (i : Test t d) (j : Fin d) : ℝ := (i j).val

def combine (t d : ℕ) : Vec d →ₗ[ℝ] (Test t d → ℝ) :=
  LinearMap.pi fun i => ∑ j, weight i j • (LinearMap.proj j : Vec d →ₗ[ℝ] ℝ)

theorem combine_apply (u : Vec d) (i : Test t d) :
    combine t d u i = ∑ j, weight i j * u j := by
  simp only [combine,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.proj_apply,smul_eq_mul]

def forms (Q : Fin d → BiAffine r s) (i : Test t d) : BiAffine r s where
  const := ∑ j, weight i j * (Q j).const
  left := ∑ j, weight i j • (Q j).left
  right := ∑ j, weight i j • (Q j).right
  bil := ∑ j, weight i j • (Q j).bil

theorem forms_apply (Q : Fin d → BiAffine r s) (i : Test t d) (x : Vec r) (y : Vec s) :
    (forms Q i).eval x y = ∑ j, weight i j * (Q j).eval x y := by
  simp only [BiAffine.eval,forms,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,mul_add,sum_add_distrib]

theorem lifts_le {Z : ZMod p → Vec r} (h : Lifts m Z) (hm : m ≤ n) : Lifts n Z := by
  refine ⟨h.size.trans hm,fun x i => (h.bound x i).trans
    (pow_le_pow_right₀ (by norm_num) hm),h.character,?_⟩
  intro _
  exact Nat.le_trans h.regular (Nat.pow_le_pow_right (by decide) hm)

theorem rank_map {S : ZMod p → Prop} {g : ZMod p → Vec d}
    (h : LineRank m S g) (hle : m ≤ n) (U : Vec d →ₗ[ℝ] (I → ℝ)) :
    Rank n S (fun x => U (g x)) := by
  obtain ⟨a,ha,M,c,h⟩ := h
  refine ⟨a,ha.trans hle,U.comp M,U c,fun x hx => ?_⟩
  obtain ⟨z,hz⟩ := h x hx
  exact ⟨z,by dsimp only;rw [hz,map_add]; rfl⟩

theorem rank_difference {S : ZMod p → Prop} {g h : ZMod p → I → ℝ}
    (hg : Rank m S g) (hh : Rank n S h) :
    Rank (m+n) S (fun x => g x - h x) := by
  obtain ⟨a,ha,M,c,hg⟩ := hg
  obtain ⟨b,hb,N,d,hh⟩ := hh
  refine ⟨a+b,Nat.add_le_add ha hb,M.comp (Axis.fst a b) - N.comp (Axis.snd a b),c-d,
    fun x hx => ?_⟩
  obtain ⟨u,hu⟩ := hg x hx
  obtain ⟨v,hv⟩ := hh x hx
  exact ⟨Fin.append u v,by dsimp only;rw [hu,hv,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    fst_append,snd_append,add_sub_add_comm]⟩

theorem rank_coord {S : ZMod p → Prop} {Z : ZMod p → Vec r}
    (B : I → BiAffine r s) (y : Vec s) :
    Rank r S (fun a i => (B i).eval (Z a) y) := by
  let M : Vec r →ₗ[ℝ] (I → ℝ) := LinearMap.pi fun i => (B i).left + (B i).bil.flip y
  refine ⟨r,le_rfl,M,fun i => (B i).const + (B i).right y,fun a _ => ⟨Z a,?_⟩⟩
  funext i
  change (B i).eval (Z a) y = (B i).const + (B i).right y + ((B i).left (Z a) + (B i).bil (Z a) y)
  unfold BiAffine.eval
  abel

def firstCost (A : ℕ) := 2*A+1

theorem combine_bound {u : Vec d} (hd : d ≤ A*t^9)
    (hu : ∀ j, |u j| ≤ (2:ℝ)^(A*t^9)) (i : Test t d) :
    |combine t d u i| ≤ (2:ℝ)^(firstCost A*t^9) := by
  have hd' : (d:ℝ) ≤ 2^(A*t^9) := by exact_mod_cast hd.trans Nat.lt_two_pow_self.le
  rw [combine_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (g := fun _ => (2:ℝ)^(t^9)*2^(A*t^9)) ?_).trans ?_
  · intro j _
    have hw : |weight i j| ≤ 2^(t^9) := by
      rw [weight,abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (i j).isLt.le
    rw [abs_mul]
    exact mul_le_mul hw (hu j) (abs_nonneg _) (by positivity)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hd' (by positivity : 0 ≤ (2:ℝ)^(t^9)*2^(A*t^9))).trans
  rw [← pow_add,← pow_add,show A*t^9+(t^9+A*t^9)=firstCost A*t^9 by unfold firstCost;ring]

def applyTests (t : ℕ) (f : ZMod p → ZMod p → Vec d) (a x : ZMod p) :=
  combine t d (f a x)

variable [NeZero p] {D : Domain p} {Z : ZMod p → Vec r} {Y : ZMod p → Vec s}
  {Q : Fin d → BiAffine r s} {f : ZMod p → ZMod p → Vec d}

theorem first (h : Normal A t D Z Y Q f) :
    Input (firstCost A) t D Z Y (forms Q) (applyTests t f) := by
  have he := Nat.mul_le_mul_right (t^8) (show A ≤ firstCost A by unfold firstCost;omega)
  refine ⟨(eps_le he).trans h.density,lifts_le h.left he,lifts_le h.right he,h.freimanZ,
    fun a => rank_map (h.rows a) he (combine t d),?_,?_⟩
  · exact fun a x hx i => combine_bound h.size (h.bound a x hx) i
  intro a x hx i
  choose k hk using h.congr a x hx
  refine ⟨∑ j, ((i j).val:ℤ)*k j,?_⟩
  simp only [value,applyTests,combine_apply,forms_apply,← sum_sub_distrib,
    Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  exact sum_congr rfl (fun j _ => by rw [← mul_sub,hk];rfl)

end BothAxes
end Cyclic.Orders.NearFour.Exact
end
