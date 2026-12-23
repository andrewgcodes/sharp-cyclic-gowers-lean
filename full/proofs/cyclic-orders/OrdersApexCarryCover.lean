import OrdersApexCarryDefs
import OrdersUnitsOrbitDefs
import OrdersBracketCircle

/-! Both integer lifts live on the same lattice. The common cover
has exponent a*(k-1), independent of the monomial and its coefficients. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Carry
open Nil
open scoped Classical
set_option autoImplicit false
variable {p a b d k e L : ℕ}

def reduce (p a b : ℕ) : (Fin b → ℤ) →+ Domain p a b where
  toFun x i := (x i : ZMod (p^a))
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

lemma reduce_surj (p a b : ℕ) [Fact (Nat.Prime p)] :
    Function.Surjective (reduce p a b) := by
  intro x
  refine ⟨fun i => (x i).val,?_⟩
  funext i
  exact (Int.cast_natCast _).trans (ZMod.natCast_zmod_val _)

def Compatible (ρ : Domain p (a*(k-1)) b →+ Domain p a b) : Prop :=
  ∀ n : Fin b → ℤ, ρ (reduce p (a*(k-1)) b n) = reduce p a b n

def BasedOrbit (k e : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {p a b : ℕ} [Fact (Nat.Prime p)], k < p →
    ∀ {ρ : Domain p (a*(k-1)) b →+ Domain p a b}, Compatible (k := k) ρ →
    ∀ {d L : ℕ}, 2 ≤ L → d ≤ L → ∀ (G : Model d), G.step = e → G.ChartBound ((2:ℝ)^L) →
    ∀ (r : Domain p a b → Vec d), G.Polynomial r → r 0 = 0 → (∀ x, ‖r x‖ ≤ (2:ℝ)^L) →
    ∀ (v : Domain p a b → ℝ), IntegralLift (k-e) L v →
    ∀ Q : Bin.Index G, Bin.grade G Q = e →
      ∃ Z, Trans.Witness G Q (k-1) k (L^C) (r ∘ ρ) (v ∘ ρ) Z

theorem based_orbit (hek : e+1 < k) (ho : Trans.Orbit e (k-1) k) : BasedOrbit k e := by
  obtain ⟨C,hC,H⟩ := ho
  refine ⟨C,hC,?_⟩
  intro p a b _ hp ρ hρ d L hL hd G hs hc r hr hr₀ hb v hv Q hQ
  let s := k-1-e
  have hs' : 1 ≤ s := by unfold s;omega
  have hv' : IntegralLift (s+1) L v := by rwa [show s+1 = k-e by unfold s;omega]
  obtain ⟨g,hg,hcube,he,_,hi⟩ := Vertical.lift_based (p := p) (a := a) hr hr₀
  obtain ⟨l,hl,hbool,hlv,hli⟩ := Vertical.lift_integral (p := p) (a := a) hs' hv'
  let π := reduce p (a*(k-1)) b
  apply H hL hd G hs hc Q hQ π (reduce_surj _ _ _) (r ∘ ρ) (v ∘ ρ)
    (fun _ => hb _) (fun _ => hv.1 _) g l hcube hbool
  · intro x
    rw [Function.comp_apply,hρ x]
    exact he x
  · intro x
    rw [Function.comp_apply,hρ x]
    exact hlv x
  intro x y hxy z hz
  refine Vertical.period_of_eq (p := p) (a := a) (s := s) (g := g)
    (by omega) (by unfold s;omega) ?_ hi hl hli x y ?_ Q z hz
  · intro n
    simpa only [zero_add] using hg 0 n
  intro i
  rw [show s+G.step = k-1 by unfold s;omega]
  exact congrFun hxy i

#print axioms reduce_surj
#print axioms based_orbit
end Cyclic.Orders.Agreement.Carry
end
