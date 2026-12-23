import OrdersMomentsExactFourAnnihilator

/-! A short spanning set provides bounded representatives modulo its
integer span. We count the bounded words directly, including wraps. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

namespace Saturate

variable {p d : ℕ} {U : Fin d → ZMod p} {S : Finset (ZMod p)}

def aligned (U : Fin d → ZMod p) : Submodule ℤ (Z d) where
  carrier := {z | ∃ x : ZMod p, ∀ i, (z i:ZMod p) = U i*x}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro z w ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y,by intro i; simp [hx,hy,mul_add]⟩
  smul_mem' := by
    rintro n z ⟨x,hx⟩
    exact ⟨(n:ZMod p)*x,by intro i; simp [hx];ring⟩

def fibre (U : Fin d → ZMod p) (S : Finset (ZMod p)) :=
  Submodule.span ℚ (Set.range fun x : ↥S => rat d (gridLift U x))

variable [NeZero p]

lemma aligned_lift (U : Fin d → ZMod p) (x : ZMod p) : gridLift U x ∈ aligned U :=
  ⟨x,fun _ => rep_cast _⟩

lemma representative (Γ : Submodule ℤ (Z d))
    (hΓ : ∀ x ∈ S, gridLift U x ∈ Γ) (z : Z d) (hz : rat d z ∈ fibre U S) :
    ∃ v ∈ Γ, ∀ i, |z i - v i| ≤ (d:ℤ)*p := by
  let r := finrank ℚ (fibre U S)
  have hr : r ≤ d := by simpa [Q,r] using (fibre U S).finrank_le
  obtain ⟨f,hf,hs,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ
    (Set.range fun x : ↥S => rat d (gridLift U x))
  choose x hx using hf
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hs.symm ▸ hz :
    rat d z ∈ Submodule.span ℚ (Set.range f))
  let y := fun j => gridLift U (x j)
  let v := ∑ j, ⌊a j⌋ • y j
  refine ⟨v,Γ.sum_mem (fun j _ => Γ.smul_mem _ (hΓ _ (x j).2)),?_⟩
  intro i
  have he : ((z i - v i:ℤ):ℚ) = ∑ j, (a j - ⌊a j⌋) * (y j i:ℚ) := by
    have hh := congrFun ha i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← hx,rat_apply] at hh
    simp only [v,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sub,Int.cast_sum,
      Int.cast_mul,sub_mul,sum_sub_distrib]
    exact congrArg (· - ∑ j, (⌊a j⌋:ℚ) * (y j i:ℚ)) hh.symm
  have hbound (j) : |(a j - ⌊a j⌋) * (y j i:ℚ)| ≤ p := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    refine (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one (a j)).le).trans ?_
    exact_mod_cast rep_abs (U i*(x j).val)
  have h : |((z i-v i:ℤ):ℚ)| ≤ (d:ℚ)*p := by
    rw [he]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hbound j).trans ?_)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (by positivity)
  exact_mod_cast h

lemma coordinate_wrap {z : ℤ} (h : |z| ≤ ((d:ℤ)+1)*p) :
    ∃ j : ℤ, |j| ≤ d+2 ∧ z = (z:ZMod p).val + j*p := by
  have hp : (0:ℤ) < p := by exact_mod_cast NeZero.pos p
  have hc : ((z - ((z:ZMod p).val:ℤ) : ℤ) : ZMod p) = 0 := by simp
  obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hc
  have he : z = ((z:ZMod p).val:ℤ) + j*p := by linarith
  refine ⟨j,?_,he⟩
  have h₁ : ((z:ZMod p).val:ℤ) < p := by exact_mod_cast (z:ZMod p).val_lt
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp]
  rw [abs_le] at h ⊢
  constructor <;> linarith [show (0:ℤ) ≤ (z:ZMod p).val by positivity]

lemma bounded_count {X : Type} [Fintype X] (v : X → Z d) (hi : Function.Injective v)
    (ha : ∀ x, v x ∈ aligned U) (hb : ∀ x i, |v x i| ≤ ((d:ℤ)+1)*p) :
    Fintype.card X ≤ p * (2*d+5)^d := by
  choose y hy using fun x => (ha x : ∃ t, ∀ i, (v x i:ZMod p) = U i*t)
  choose j hj he using fun x i => coordinate_wrap (hb x i)
  let I := Icc (-((d:ℤ)+2)) ((d:ℤ)+2)
  let f : X → ZMod p × (Fin d → ↥I) := fun x =>
    (y x,fun i => ⟨j x i,mem_Icc.mpr (abs_le.mp (hj x i))⟩)
  have hf : Function.Injective f := by
    intro x z hx
    have h₁ : y x = y z := congrArg Prod.fst hx
    apply hi
    ext i
    have h₂ : j x i = j z i := congrArg Subtype.val (congrFun (congrArg Prod.snd hx) i)
    exact (he x i).trans (by rw [hy,h₁,h₂,← hy];exact (he z i).symm)
  refine (Fintype.card_le_of_injective f hf).trans_eq ?_
  rw [Fintype.card_prod,ZMod.card,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  rw [show I.card = 2*d+5 by unfold I; rw [Int.card_Icc]; omega]

#print axioms representative
#print axioms bounded_count
end Saturate
end Cyclic.Orders.NearFour.Exact
end
