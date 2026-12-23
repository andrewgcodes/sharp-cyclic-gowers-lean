import OrdersGowersExactFourDefs
import OrdersFibreExactFourKernelDefs
import OrdersCoordExactFourDefs
import Mathlib.LinearAlgebra.Multilinear.Basic

noncomputable section
namespace Cyclic.Orders.Flag
open Gowers NearFour NearFour.Exact Finset
open Sharp (eps)
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

abbrev X (p r : ℕ) := Fin r → ZMod p
abbrev Word (r : ℕ) := Finset (Fin r)
abbrev Tensor (r m : ℕ) :=
  MultilinearMap ℝ (fun _ : Fin r => Vec m) (Vec m →ₗ[ℝ] ℝ)

variable {p r m d : ℕ}

def corner (F : Word r → ZMod p → ℂ) (h : X p r) (x : ZMod p) :=
  ∏ w : Word r, twist (r-w.card) (F w (vertex h x w))

def der (f : ZMod p → ℂ) (h : X p r) (x : ZMod p) := corner (fun _ => f) h x

def avg [NeZero p] (f : ZMod p → ℂ) (h : X p r) := 𝔼 x, der f h x

def centered (γ : Fin m → ZMod p) (y : ZMod p) : Vec m := fun i => center (γ i*y)

def Proper (b : Fin r → X p r → Vec m →ₗ[ℝ] ℝ) : Prop :=
  ∀ i h y, b i (Function.update h i y) = b i h

def skew (T : Tensor r m) (i : Fin r) (l x : Vec m) (z : Fin r → Vec m) :=
  T (Function.update z i x) l - T (Function.update z i l) x

structure Graph [NeZero p] (n : ℕ) (f : ZMod p → ℂ)
    (γ : Fin m → ZMod p) (χ : Fin d → ZMod p) (Z : ZMod p → Vec m)
    (T : Tensor r m) (b : Fin r → X p r → Vec m →ₗ[ℝ] ℝ)
    (E : X p r → Prop) (ξ : X p r → ZMod p) : Prop where
  lifts : Lifts n Z
  char : ∀ x, Congruent γ x (Z x)
  clock : ∃ i, γ i = 1
  proper : Proper b
  popular : eps n ≤ Cube.pr E
  heavy : ∀ h, E h → eps n ≤ ‖hat (der f h) (ξ h)‖
  tracks : ∀ h, E h → ∀ y, Bohr γ (eps n) y → Bohr χ (eps n) y →
    ∃ i : ℤ, |((ξ h).val:ℝ)*y.val/p -
      (T (Z ∘ h) + ∑ j, b j h) (centered γ y) - i| ≤
        2^n * max ‖centered γ y‖ ‖centered χ y‖

structure Packet [NeZero p] (n : ℕ) (f : ZMod p → ℂ)
    (γ : Fin m → ZMod p) (χ : Fin d → ZMod p) (Z : ZMod p → Vec m)
    (T : Tensor r m) (s : X p r) (E : X p r → Prop) (ξ : X p r → ZMod p) : Prop where
  lifts : Lifts n Z
  char : ∀ x, Congruent γ x (Z x)
  clock : ∃ i, γ i = 1
  symm : ∀ z (σ : Equiv.Perm (Fin r)), T (z ∘ σ) = T z
  popular : eps n ≤ Cube.pr E
  heavy : ∀ h, E h → eps n ≤ ‖hat (der f h) (ξ h)‖
  tracks : ∀ h, E h → Tracks γ χ (2^n) (T (fun i => edge Z (s i) (h i))) (ξ h)

end Cyclic.Orders.Flag
end
