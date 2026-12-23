import OrdersNetworkNearFourPower

noncomputable section
namespace Cyclic.Orders.NearFour.Kernel
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Law
variable {ω ι τ σ α β : Type}
  [Fintype ω] [Fintype ι] [Fintype τ] [Fintype σ] [Fintype α] [Fintype β]
variable {G : Type} [AddCommGroup G] [Fintype G]
variable {q : ℝ} {n r : ℕ}

variable (p : Law ω) (T : ω → τ) (m : ω → Law α) (v : ω → Law β)

def drop (u : ω → Law σ) : ℝ := p.residual T v u - p.residual T v (m ⋈ᵏ u)

lemma exact_drop (u : ω → Law σ) (q : Law ι) (A : ι → α) (B : ι → β)
    (U : ι → σ) (Z : ι → τ)
    (h : q.map ((B ⊗ᵥ A ⊗ᵥ U) ⊗ᵥ Z) = p.experiment T (v ⋈ᵏ m ⋈ᵏ u)) :
    q.CMI A B (U ⊗ᵥ Z) = drop p T m v u := by
  have hu : q.cond U Z = p.kH T u :=
    p.exp_extract T _ q _ _ h (fun i => i.2.2) u (by
      intro i; apply avg_ext; intro f; simp [together])
  have hbu : q.cond (B ⊗ᵥ U) Z = p.kH T (v ⋈ᵏ u) :=
    p.exp_extract T _ q _ _ h (fun i => (i.1,i.2.2)) (v ⋈ᵏ u) (by
      intro i; apply avg_ext; intro f; simp [together])
  have hau : q.cond (A ⊗ᵥ U) Z = p.kH T (m ⋈ᵏ u) :=
    p.exp_extract T _ q _ _ h Prod.snd _ (by intro i; apply avg_ext; intro f; simp [together])
  have hbau := p.kH_eq T _ h
  rw [cond_pair_chain] at hbu hau
  rw [cond_pair_chain,cond_pair_chain] at hbau
  rw [CMI_swap,CMI_as_drop]
  rw [show q.cond B (A ⊗ᵥ U ⊗ᵥ Z) = q.cond B ((A ⊗ᵥ U) ⊗ᵥ Z) by
    apply q.cond_ext (fun _ _ => Iff.rfl)
    simp [pair,and_assoc]]
  unfold drop Law.residual
  linarith only [hu,hbu,hau,hbau]

lemma drop_nn (u : ω → Law σ) : 0 ≤ drop p T m v u := by
  let w := p.extend (v ⋈ᵏ m ⋈ᵏ u)
  let A := fun z : ω × β × α × σ => z.2.2.1
  let B := fun z : ω × β × α × σ => z.2.1
  let U := fun z : ω × β × α × σ => z.2.2.2
  have h : w.map ((B ⊗ᵥ A ⊗ᵥ U) ⊗ᵥ (T ∘ Prod.fst)) = p.experiment T (v ⋈ᵏ m ⋈ᵏ u) :=
    avg_ext (by intro f; simp [w,A,B,U,pair])
  rw [← exact_drop _ _ _ _ _ _ _ _ _ _ h]
  exact w.CMI_nonneg _ _ _

/-- Train the same channel against both marginals. The two residual
entropy decreases telescope even when the two shifts differ. -/
theorem train (v' : ω → Law β) (n : ℕ) (hn : 0 < n) (b : ℝ)
    (hm : p.kI T m ≤ b) (hv : p.kI T v ≤ b) (hv' : p.kI T v' ≤ b) :
    ∃ (σ : Type) (_ : Fintype σ) (u : ω → Law σ),
       p.kI T u ≤ (n:ℝ)*b ∧ drop p T m v u ≤ 2*b/n ∧ drop p T m v' u ≤ 2*b/n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hb0 := (p.kI_nonneg T m).trans hm
  by_contra h
  have bad {δ : Type} [Fintype δ] (u : ω → Law δ)
      (hu : p.kI T u ≤ (n:ℝ)*b) : 2*b/n < drop p T m v u + drop p T m v' u := by
    by_contra! hh
    exact h ⟨δ,inferInstance,u,hu,le_trans (le_add_of_nonneg_right
      (drop_nn p T m v' u)) hh,le_trans (le_add_of_nonneg_left (drop_nn p T m v u)) hh⟩
  let B := p.kH T v + p.kH T v'
  have iter (j : ℕ) (hj : j ≤ n) :
      ∃ (δ : Type) (_ : Fintype δ) (u : ω → Law δ),
        p.kI T u ≤ ((j:ℝ)+1)*b ∧
        p.residual T v u + p.residual T v' u ≤ B - (j:ℝ)*(2*b/n) ∧
        (0 < j → p.residual T v u + p.residual T v' u < B - (j:ℝ)*(2*b/n)) := by
    induction j with
    | zero =>
      refine ⟨α,inferInstance,m,by simpa using hm,?_,by simp⟩
      simpa only [Nat.cast_zero,zero_mul,sub_zero,Law.residual,B] using
        add_le_add (p.kH_gain T v m) (p.kH_gain T v' m)
    | succ j ih =>
      obtain ⟨δ,inst,u,hu,hu',_⟩ := ih (Nat.le_of_succ_le hj)
      have hle : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
      have hg := bad u (hu.trans (mul_le_mul_of_nonneg_right hle hb0))
      unfold drop at hg
      have hdec : p.residual T v (m ⋈ᵏ u) + p.residual T v' (m ⋈ᵏ u) <
          B - ((j+1:ℕ):ℝ)*(2*b/n) := by
        rw [Nat.cast_succ,add_mul,one_mul]
        linarith only [hu',hg]
      refine ⟨α × δ,inferInstance,m ⋈ᵏ u,?_,hdec.le,fun _ => hdec⟩
      rw [Nat.cast_succ,add_mul _ 1,one_mul]
      exact (p.kI_gain T m u).trans (add_le_add hu hm)
  obtain ⟨δ,inst,u,_,_,hd⟩ := iter n le_rfl
  have h1 := hd hn
  rw [mul_div_cancel₀ _ hp.ne'] at h1
  unfold B Law.residual at h1
  unfold kI at hv hv'
  linarith only [h1,hv,hv',p.kH_lower T v u,p.kH_lower T v' u]

#print axioms train

end Cyclic.Orders.NearFour.Kernel
end
