import DenomScalarRound

/-! The first Cauchy–Schwarz reflection removes a fixed additive carry,
after which the existing exact cube reflection theorem applies. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cyclic.Denom.Scalar
open Counting Cube Exact
set_option autoImplicit false

variable {V : Type} [AddCommGroup V]
variable {ι : Type} [Fintype ι]
variable {a b d k l n r : ℕ}


variable {H : Type} [AddCommGroup H] [Fintype H] {K : ℝ}

def foot (f : H → V) (R : H → Prop) (v : V) (t : Trip H) (x : H) :=
  R x ∧ plane f x t.2.1 t.2.2 - plane f t.1 t.2.1 t.2.2 = v

theorem first_reflection (f : H → V) (R : H → Prop) (v : V)
    {δ : ℝ} (hp : 0 < δ)
    (h : δ * size H^4 ≤ num (fun u : Box H => R u.1 ∧ delta f u = v)) :
    δ^2 * size H^4 ≤ num (half f (fun x _ _ => R x)) := by
  let B := foot f R v
  let A := half f (fun x _ _ => R x)
  have h₁ : δ * size H^4 ≤ num (fun z : Trip H × H => B z.1 z.2) := by
    apply h.trans
    apply num_inj (fun u => ((u.1+u.2.1,u.2.2),u.1))
    · rintro ⟨x,a,b,c⟩ ⟨hx,he⟩
      rw [delta_planes] at he
      exact ⟨hx,he⟩
    · rintro ⟨x,a,t⟩ ⟨y,b,s⟩ _ _ e
      simp only [Prod.mk.injEq] at e
      obtain ⟨⟨he,rfl⟩,rfl⟩ := e
      rw [add_left_cancel he]
  have h₂ : num (fun z : Trip H × H × H => B z.1 z.2.1 ∧ B z.1 z.2.2) ≤
      num A * size H := by
    have hu : num (fun z : Box H × H => A z.1) = num A * size H := by
      simpa only [and_true,num_univ] using num_prod A (fun _ : H => True)
    rw [← hu]
    apply num_inj (fun z => ((z.2.1,z.2.2-z.2.1,z.1.2),z.1.1))
    · rintro ⟨⟨y,b,c⟩,x,x'⟩ ⟨⟨hr,hx⟩,_,hx'⟩
      refine ⟨hr,?_⟩
      dsimp only
      rw [zero_plane,add_sub_cancel]
      exact sub_left_inj.mp (hx'.trans hx.symm)
    · rintro ⟨⟨z,u⟩,x,y⟩ ⟨⟨w,v⟩,i,j⟩ _ _ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨⟨rfl,h₁,rfl⟩,rfl⟩ := he
      rw [sub_left_inj.mp h₁]
  have hn := size_pos H
  have hh := (((pow_le_pow_left₀ (by positivity) h₁ 2).trans (collisions B)).trans
    (mul_le_mul_of_nonneg_left h₂ (size_nonneg _)))
  simp only [Trip,size_prod,A] at hh
  apply le_of_mul_le_mul_right _ (pow_pos hn 4)
  linarith only [hh]

theorem fixed_carry (f : H → V) (R : H → Prop) (v : V)
    (hk : 2 ≤ K) (h : 1/K^a ≤ pr (fun u : Box H => R u.1 ∧ delta f u = v)) :
    size H^4/K^(a*16) ≤ cubeCount R f := by
  have hp : 0 < K := by linarith
  rw [le_pr,box_size] at h
  have hh := first_reflection f R v (by positivity) h
  have ht := reflected f R _ (by positivity) hh
  rw [← pow_mul,div_pow,one_pow,← pow_mul,div_mul_eq_mul_div,one_mul] at ht
  exact ht

def rich (f : H → V) (v : V) (K : ℝ) (x : H) :=
  1/K^16 ≤ pr (fun t : Trip H => delta f (x,t) = v)

theorem rich_count (f : H → V) (v : V) (hk : 2 ≤ K) {R : H → Prop}
    (hr : ∀ x, R x → rich f v K x) (h : size H/K^16 ≤ num R) :
    size H^4/K^512 ≤ cubeCount R f := by
  have hh := pr_partial R (fun x (t : Trip H) => R x ∧ delta f (x,t) = v)
    (b := 1/K^16) (fun x hx => (hr x hx).trans (pr_mono fun _ h => ⟨hx,h⟩))
  apply fixed_carry (a := 32) f R v hk
  apply le_trans _ hh
  have hp : 0 < K := by linarith
  have he := mul_le_mul_of_nonneg_right ((popular _ _).mpr h)
    (by positivity : (0:ℝ) ≤ 1/K^16)
  rw [div_mul_div_comm,one_mul,← pow_add] at he
  exact he

theorem rare (f : H → V) (v : V) (hk : 2 ≤ K) :
    pr (fun u : Box H => delta f u = v ∧ ¬ rich f v K u.1) ≤ 1/K^16 := by
  have hp : 0 < K := by linarith
  rw [pr_pair (fun x (t : Trip H) => delta f (x,t) = v ∧ ¬ rich f v K x)]
  apply Law.avg_of_le
  intro x _
  by_cases he : rich f v K x
  · simp [he,pr_num,num]
    positivity
  · simpa only [he,not_false_eq_true,and_true] using (lt_of_not_ge he).le

#print axioms first_reflection
#print axioms rich_count
end Cyclic.Denom.Scalar
end
