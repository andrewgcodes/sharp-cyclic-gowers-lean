import OrdersNetworkQuantBudget
import OrdersFibreAgreement
import OrdersFibreTest

/-! A single orbit, for all the fibres at once. Agreement is used only
at points in the good set, after choosing the total orbit. -/

noncomputable section
namespace Cyclic.Orders.Fibre
open Gowers Gowers.Glue
open Nil.Quant
set_option autoImplicit false

variable {p s : ℕ}

def eraseAxis (i : Fin (s+1)) : X p (s+1) →+ X p s where
  toFun x j := x (i.succAbove j)
  map_zero' := rfl
  map_add' _ _ := rfl

def atAxis (i : Fin (s+1)) : X p (s+1) →+ ZMod p where
  toFun x := x i
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma eraseAxis_axis (i : Fin (s+1)) (a : X p s) (y : ZMod p) :
    eraseAxis i (axis i a y) = a := funext (Fin.insertNth_apply_succAbove (α:=fun _ => ZMod p) i y a)

@[simp] lemma atAxis_axis (i : Fin (s+1)) (a : X p s) (y : ZMod p) :
    atAxis i (axis i a y) = y := Fin.insertNth_apply_same (α:=fun _ => ZMod p) i y a

theorem uniform_slice (r : ℕ) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ {p s d B : ℕ} [NeZero p], 2 ≤ B → d ≤ B →
    ∀ (G : Nil.Model d), G.step = r → G.ChartBound ((2:ℝ)^B) →
    ∀ (g : X p s → Nil.Vec d), G.Polynomial g →
    ∀ (F : Nil.Vec d → ℝ), Nil.Bin.Form G r F →
    ∀ (i : Fin (s+1)), ∃ ρ : DistFn p (s+1), Distance (r+1) (B^c) ρ ∧
    ∀ (a : X p s), ‖g a‖ ≤ (2:ℝ)^B → ∀ (q : ℝ), (∃ n : ℤ, (p:ℝ)*q = n) →
      (∃ l : ℤ, q - F (g a) = l) → ∀ y y' : ZMod p,
      |(e (q*y.val)).re - (e (q*y'.val)).re| ≤ ρ (axis i a y) (axis i a y') := by
  obtain ⟨c,hc,ht⟩ := prepare r
  refine ⟨c,hc,?_⟩
  intro p s d B _ hB hd G hk hg g hpoly F hF i
  obtain ⟨hdim,M,hm,h₀,h₁,h₂,hl,hen⟩ := ht hB hd G hk hg
  rw [← hk] at hF
  obtain ⟨J,E,hJ,hE,hr⟩ := rounding G p hF
  let L := clock G
  let S := group L
  let f : X p (s+1) → Nil.Vec (dim L) := fun x =>
    (lift L J hJ).toFun (join (tick (atAxis i x)) (g (eraseAxis i x)))
  have h₃ : G.Polynomial (fun x : X p (s+1) => g (eraseAxis i x)) := by
    simpa only [zero_add] using hpoly.comp_add (eraseAxis i) 0
  have h₄ := polynomial G (atAxis (p:=p) i) h₃
  have hp : S.Polynomial f := (lift L J hJ).polynomial h₄
  refine ⟨fun x y => Nil.Quant.cost G M * S.dist (f x) (f y),
    ⟨dim L,hdim,S,show S.step = r+1 from congrArg Nat.succ hk,hl.mono h₁,f,hp,Nil.Quant.cost G M,cost_one G hl.one,
      h₂,fun _ _ => rfl⟩,?_⟩
  intro a ha q hq hf y y'
  simp only [f,eraseAxis_axis,atAxis_axis]
  exact fibre G (hg.mono h₀) hm (ha.trans h₀) hl hen hJ hE hr hq hf y y'

#print axioms uniform_slice
end Cyclic.Orders.Fibre
end
