import OrdersGradientSplit

/-! From the two averaged three-pair tests to every certified
endpoint pair. The model and multiplier bound are fixed before
the pair and before the tolerance in the five-pair test. -/
noncomputable section
namespace Cyclic.Orders.Joint.Gradient
open Finset Rectify
open Cube (pr)
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}
variable {X I : Type} [AddCommGroup X] [Fintype I] [Nonempty I]
variable {J U : Type} [Fintype J] [Fintype U] [Nonempty U]

def Tests (π : E →+ G) (M : ℕ) (R : ℝ) (D : X → G) (v : I → X) (u : U → X) :=
  pr (fun z : I × I => ¬ Pass π M R D (v z.1) (v z.2)) ≤ 1/100 ∧
  pr (fun z : U × I => ¬ Pass π M R D (u z.1) (v z.2)) ≤ 1/2000

theorem slope (hdiv : ∀ g : G, ∀ m : ℕ, 1 ≤ m → ∃ f, m • f = g)
    (T : J → ℕ) (D : (J → ℤ) → G) (v : I → J → ℤ) (u : U → J → ℤ)
    (hs : ∀ x, Within T x → Shift v x)
    (hu : ∀ j, Within (inner T) (u j))
    (h : Long π L) (hL : Enough L M R) (ha : Tests π M R D v u) :
    ∃ A : (J → ℤ) →+ G, pr (fun i => ¬ Admissible π (height M) (price J M R)
      (D (u i)-A (u i))) ≤ 1/100 := by
  obtain ⟨A,hA⟩ := fit_box hdiv T D v hs h hL ha.1
  refine ⟨A, (Cube.pr_mono ?_).trans
    (tail (fun i j => ¬ Pass π M R D (u i) (v j)) ha.2)⟩
  exact fun i hi he => hi (hA _ (hu i) he)

theorem gradient (hdiv : ∀ g : G, ∀ m : ℕ, 1 ≤ m → ∃ f, m • f = g)
    (T : J → ℕ) (D : (J → ℤ) → G)
    (h : Long π L) (hL : Enough L M R)
    (ha : Tests π M R D (base (H:=fun i => T i/4)) (base (H:=inner (inner T)))) :
    let Y := inner (inner T)
    ∃ A : (J → ℤ) →+ G, ∀ {B : ℕ} {S : ℝ} (a : ℕ) (k l : J → ℤ) (g : G),
      Within (inner Y) k → Within (inner Y) l →
      pr (fun z : Sample Y × Sample Y =>
        ¬ Join π B S D a k l g (base z.1) (base z.2)) ≤ 1/4 →
      Admissible π (total B (height M)) (cost B (height M) a S (price J M R))
        (g-A (a • k+l)) := by
  intro Y
  have hu (y : Sample Y) : Within Y (base y) := by
    intro i
    simp only [base,Int.natAbs_natCast]
    exact Nat.le_of_lt_succ (y i).isLt
  obtain ⟨A,hA⟩ := slope hdiv (inner T) D _ _ (central T).shift hu h hL ha
  refine ⟨A,?_⟩
  intro B S a k l g hk hl he
  have move (x) (hx : Within (inner Y) x) : Shift (base (H:=Y)) x :=
    translation Y _ (fun i => by
      apply le_trans _ (Nat.mul_div_le (Y i) (1000*Fintype.card J))
      exact Nat.mul_le_mul_right _ (by omega)) hx
  exact endpoint D A a k l g _ (move k hk) (move l hl) hA he

#print axioms slope
#print axioms gradient
end Cyclic.Orders.Joint.Gradient
end
