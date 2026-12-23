import OrdersTallSystems

/-! Use the original recharting proof on the two
different scales. Only the larger bit budget is charged to
the bounded integer correction. The multiplier still has
the smaller label budget. -/
noncomputable section
namespace Cyclic.Orders.Joint.Tall
open Finset
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable [Scale] {p r s r' s' d m n A B C t : ℕ}
    {Z : ZMod p → Vec r} {Y : ZMod p → Vec s}
    {D : ZMod p × ZMod p → Prop}


def Rechart : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p →
    ∀ {r s d : ℕ} (S : ZMod p × ZMod p → Prop) (Z : ZMod p → Vec r)
      (Y : ZMod p → Vec s) (f : ZMod p → ZMod p → Vec d), d ≤ A*t^wordExp →
      eps (A*t^labelExp) ≤ Cube.pr S → Lifts (A*t^labelExp) Z → Lifts (A*t^labelExp) Y →
      (∀ a x, S (a,x) → ∀ i, |f a x i| ≤ (2:ℝ)^(A*t^wordExp)) → Ready A t S Z Y f →
      ∃ r' s' : ℕ, ∃ (Z' : ZMod p → Vec r') (Y' : ZMod p → Vec s'),
        Lifts (C*t^labelExp) Z' ∧ Lifts (C*t^labelExp) Y' ∧ Extends Z Z' ∧ Extends Y Y' ∧
        Resolved C t S Z' Y' f

open NearFour.Exact.Rechart

theorem rechart : Rechart := by
  intro A hA
  obtain ⟨B,hB,henlarge⟩ := enlarge A hA
  let C := (A+9*B)*7
  have hC : 6*B ≤ C := by unfold C; omega
  refine ⟨C,by omega,?_⟩
  intro t ht
  obtain ⟨R,hR⟩ := henlarge (t^labelExp) (ht.trans (Nat.le_self_pow (by have := label_lower;omega) _))
  refine ⟨R,?_⟩
  intro p _ hp r s d S Z Y f hd hS hZ hY hf hready
  have hproj := projected hS
  obtain ⟨r',Z',hZ',hπ,⟨X⟩⟩ := hR hp hZ hproj.1 (A*t^wordExp)
  obtain ⟨s',Y',hY',hρ,⟨W⟩⟩ := hR hp hY hproj.2 (A*t^wordExp)
  have hscale : B*t^labelExp ≤ C*t^labelExp := Nat.mul_le_mul_right _ (by omega)
  refine ⟨r',s',Z',Y',hZ'.mono hscale,hY'.mono hscale,hπ,hρ,?_⟩
  obtain ⟨T,hcard,hshort,hterms⟩ := hready
  refine ⟨X.q * W.q,T,Nat.mul_pos X.lower W.lower,?_,?_,hshort,?_⟩
  · refine (multiplier X W).trans (Nat.pow_le_pow_right (by decide) ?_)
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hC
  · exact hcard.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (by omega))))
  have hterm : (A*t^wordExp+9*(B*t^labelExp))*7 ≤ C*t^wordExp := by
    calc
      _ ≤ (A*t^wordExp+9*(B*t^wordExp))*7 := by
        have hpow : t^labelExp ≤ t^wordExp := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
        gcongr
      _ = C*t^wordExp := by unfold C; ring
  have h₁ : t^wordExp ≤ A*t^wordExp := Nat.le_mul_of_pos_left _ hA
  have hn : 1 ≤ B*t^labelExp := Nat.mul_pos (by omega) (by positivity)
  intro v hv
  obtain ⟨F,L,hF,hL⟩ := hterms v hv
  obtain ⟨P,hP⟩ := test_row hn X W hπ hρ hZ'.size hY'.size hd hf v
    (fun i => (hshort v hv i).trans (Nat.pow_le_pow_right (by decide) (by omega))) hF hL
  refine ⟨P,fun a x h => ?_⟩
  obtain ⟨z,hz,he⟩ := hP a x h
  exact ⟨z,hz.trans (Nat.pow_le_pow_right (by decide) hterm),he⟩

def PreResolve : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ,
    ∀ {p : ℕ} [Fact (Nat.Prime p)], R ≤ p →
    ∀ {r s d : ℕ} (D : ZMod p × ZMod p → Prop) (Z : ZMod p → Vec r)
      (Y : ZMod p → Vec s) (Q : Fin d → BiAffine r s) (f : ZMod p → ZMod p → Vec d),
      Normal A t D Z Y Q f →
      ∃ S : ZMod p × ZMod p → Prop, (∀ u, S u → D u) ∧ eps (C*t^labelExp) ≤ pr S ∧
      ∃ r' s' : ℕ, ∃ (Z' : ZMod p → Vec r') (Y' : ZMod p → Vec s'),
        Lifts (C*t^labelExp) Z' ∧ Lifts (C*t^labelExp) Y' ∧ Extends Z Z' ∧ Extends Y Y' ∧
        Ready C t S Z' Y' f

theorem resolve_of_pre (hpre : PreResolve) : Resolve := by
  intro A hA
  obtain ⟨B,hB,first⟩ := hpre A hA
  obtain ⟨C,hC,second⟩ := rechart (A+B) (by omega)
  refine ⟨B+C,by omega,?_⟩
  intro t ht
  obtain ⟨R,hR⟩ := first t ht
  obtain ⟨R',hR'⟩ := second t ht
  refine ⟨max R R',?_⟩
  intro p _ hp r s d D Z Y Q f h
  obtain ⟨S,hS,hρ,r₁,s₁,Z₁,Y₁,hZ₁,hY₁,hπ,hσ,hready⟩ :=
    hR ((le_max_left _ _).trans hp) D Z Y Q f h
  have h₁ : B*t^labelExp ≤ (A+B)*t^labelExp := Nat.mul_le_mul_right _ (by omega)
  have h₂ : A*t^wordExp ≤ (A+B)*t^wordExp := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨r₂,s₂,Z₂,Y₂,hZ₂,hY₂,hπ',hσ',hres⟩ :=
    hR' ((le_max_right _ _).trans hp) S Z₁ Y₁ f (h.size.trans h₂) ((eps_le h₁).trans hρ)
      (hZ₁.mono h₁) (hY₁.mono h₁)
      (fun a x hx i => (h.bound a x (hS _ hx) i).trans (pow_le_pow_right₀ (by norm_num) h₂))
      (hready.enlarge (by omega))
  have h₃ : C*t^labelExp ≤ (B+C)*t^labelExp := Nat.mul_le_mul_right _ (by omega)
  exact ⟨S,hS,(eps_le (Nat.mul_le_mul_right _ (by omega : B ≤ B+C))).trans hρ,
    r₂,s₂,Z₂,Y₂,hZ₂.mono h₃,hY₂.mono h₃,hπ.trans hπ',hσ.trans hσ',
    hres.enlarge (by omega)⟩

#print axioms rechart
#print axioms resolve_of_pre

end Cyclic.Orders.Joint.Tall
end
