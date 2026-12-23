import OrdersPartnersNearFourValid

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

open Law.Side
variable (p : Law ω) (Q R R' : ω → Law G) (N : Law G) (u : ω → Law σ)
    (T : ω → τ) (S Sp : ω → G)

def fresh (Q : ω → Law G) (a : Both ω G σ) :=
  (Q (origin (left a))).dif (Q (origin (right a)))

def backshift (a : Both ω G σ) := Side.total (right a) - Side.total (left a)

lemma both_sim :
    let z := both p Q R R' N u T S Sp
    Sim z (newT T) D (fresh Q) ∧
    Sim z (newT T) Dp (fun i => shift (fresh Q i) (backshift i)) := by
  let Z := (ω × σ) × G
  let K := fun a : Z => Q a.1.1
  let obs : Side ω G σ → Z := (origin ⊗ᵥ tape) ⊗ᵥ Side.total
  let z := both p Q R R' N u T S Sp
  let J := ((obs ∘ left) ⊗ᵥ (obs ∘ right)) ⊗ᵥ (T ∘ (@base ω (Side ω G σ) (Side ω G σ)))
  let H := fun a : (Z × Z) × τ => (K a.1.1).dif (K a.1.2)
  let t := fun a : (Z × Z) × τ => ((a.1.1.1.2,a.1.2.1.2),a.2)
  let Y := fun a : (Z × Z) × τ => a.1.2.2 - a.1.1.2
  have h1 (U : ω → Law G) (c : G × τ) : (pick p Q U N u T c).kernel first obs K :=
    (draw p Q U N u).kernel_fibre first obs (request T) K (draw_first p T Q U N u) c
  let l := pick p Q R N u T ∘ (S ⊗ᵥ T)
  let r := pick p Q R' N u T ∘ (Sp ⊗ᵥ T)
  have hl := p.kernel_parallel l r first obs K first obs K T
    (fun _ => h1 _ _) (fun _ => h1 _ _)
  have hD : z.kernel D J H := z.kernel_comp _ _ _ hl (fun a => a.1-a.2) |>.trans
    (by
      have he (a : (Z × Z) × τ) :
          ((K a.1.1).prod (K a.1.2)).map (fun p => p.1-p.2) = H a := by
        apply avg_ext
        intro f
        simp [H]
      simp_rw [he]; rfl)
  rw [kernel_iff] at hD
  constructor
  · apply avg_ext
    intro f
    rw [avg_map,avg_experiment]
    exact hD (fun a v => f (v,t a))
  apply avg_ext
  intro f
  rw [avg_map,avg_experiment]
  simp only [avg_shift]
  have hdp (a : Both ω G σ) : Dp a = D a + backshift a := by
    unfold Dp D backshift second
    abel
  simp only [pair,hdp]
  exact hD (fun a v => f (v + Y a,t a))

omit [AddCommGroup G] in
lemma transport {Ω : Type} [Fintype Ω] (w : Law Ω) (k : Ω → ω)
    (hk : w.map k = p) (Y : Ω → G)
    (hs : Sim p T S Q) (hy : w.map (Y ⊗ᵥ (T ∘ k)) = p.map (S ⊗ᵥ T)) :
    Sim w (T ∘ k) Y (Q ∘ k) := by
  unfold Sim at *
  rw [hy,hs]
  conv_lhs => rw [← hk]
  apply avg_ext
  intro f
  simp

lemma updated_sim :
    let w := (both p Q R R' N u T S Sp).updated T
    Sim w (newT T ∘ base) (D ∘ left) (fresh Q ∘ base) ∧
    Sim w (newT T ∘ base) (Dp ∘ right) ((fun i => shift (fresh Q i) (backshift i)) ∘ base) := by
  let z := both p Q R R' N u T S Sp
  let t : Both ω G σ → _ := newT T
  let a := ((recA ∘ left) ⊗ᵥ (recA ∘ right)) ⊗ᵥ t
  let b := ((recB ∘ left) ⊗ᵥ (recB ∘ right)) ⊗ᵥ t
  obtain ⟨hl,hr⟩ := both_sim p Q R R' N u T S Sp
  have e := z.redraw_base a b
  exact ⟨transport z _ t _ _ _ e _ hl
            (z.redraw_joint_left a b t D (fun _ _ h => congrArg Prod.snd h)),
         transport z _ t _ _ _ e _ hr
            (z.redraw_joint_right a b t Dp (fun _ _ h => congrArg Prod.snd h))⟩

#print axioms updated_sim

end Cyclic.Orders.NearFour.Kernel
end
