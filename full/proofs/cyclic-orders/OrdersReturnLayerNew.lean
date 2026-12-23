import OrdersMetricFifthBounds

/-! A lower tuple has just the two complementary
arguments. Its coordinate congruences and size estimates
are needed only on the actual projected pairs. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open Cube (pr)
open NearFour (Vec Lifts BiAffine)
open TripleSlope (entry companion)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p j k n m d r s l : ℕ} {E : Point (ZMod p) → Prop} {i : Fin 3}

section
structure Opposite (p d : ℕ) where
  a : ℕ
  b : ℕ
  X : ZMod p → Vec a
  Y : ZMod p → Vec b
  H : ZMod p × ZMod p → Vec d
  Q : Fin d → BiAffine a b

def Opposite.Valid (F : Opposite p d) (n : ℕ) (E : Point (ZMod p) → Prop) (i : Fin 3) :=
  Lifts n F.X ∧ Lifts n F.Y ∧ ∀ t, E t →
    let z := companion i t
    ‖F.H z‖ ≤ 2^n ∧ ∀ a, ∃ m : ℤ, F.H z a - (F.Q a).eval (F.X z.1) (F.Y z.2) = m

theorem Opposite.Valid.mono {F : Opposite p d} (hv : F.Valid n E i) (hn : n ≤ m)
    {T : Point (ZMod p) → Prop} (ht : ∀ t, T t → E t) : F.Valid m T i := by
  refine ⟨hv.1.mono hn,hv.2.1.mono hn,?_⟩
  intro x hx
  obtain ⟨he,hq⟩ := hv.2.2 _ (ht _ hx)
  exact ⟨he.trans (pow_le_pow_right₀ (by norm_num) hn),hq⟩

theorem Opposite.Valid.integral {F : Opposite p d} (hv : F.Valid n E i)
    {x y : ZMod p} (h : Refine.shadow E i x y) (a : Fin d) :
    ∃ m : ℤ, F.H (x,y) a - (F.Q a).eval (F.X x) (F.Y y) = m := by
  obtain ⟨z,hz⟩ := h
  have he := (hv.2.2 _ hz).2 a
  rwa [(TripleSlope.on_line i (x,y) z).1] at he

#print axioms Opposite.Valid.mono
#print axioms Opposite.Valid.integral
end

/-! The original measurements need no new lifts. Read
their two visible lists and the exact opposite function from
the plane already selected on the retained triples. -/
section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {f : ZMod p → ZMod p → V}
  {T : ZMod p × ZMod p → Prop}

def old_pair (P : Menu.Plane p r s d n T f) : Opposite p d :=
  ⟨r,s,P.Z,P.Y,Function.uncurry P.E,P.Q⟩

theorem old_valid (P : Menu.Plane p r s d n T f)
    (h : ∀ t, E t → T (companion i t)) : (old_pair P).Valid n E i := by
  refine ⟨P.hz,P.hy,?_⟩
  intro x hx
  have ht := h x hx
  refine ⟨?_,P.residue _ _ ht⟩
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => by
    rw [Real.norm_eq_abs]
    exact P.bounded _ _ ht j

#print axioms old_valid
end

/-! The lower vector in the scaled slope formula is
fixed on the opposite pair before any evaluation in the
remaining variable. It has exactly the same type of visible
coordinate congruence as the original measurements. -/
section
variable {G V : Type} [AddCommGroup G] [AddCommGroup V] [Module ℝ V]
    {π : Vec r →+ G} {g : V →+ G} {f : ZMod p → ZMod p → G}

def new_pair (P : MetricWord.Witness π g E i f n d) : Opposite p d :=
  ⟨P.a,P.b,P.X,P.Y,P.gate,MetricWord.residue P.P⟩

lemma new_valid (P : MetricWord.Witness π g E i f n d) : (new_pair P).Valid n E i :=
  ⟨P.hx,P.hy,fun _ hx => ⟨(P.gate_spec hx).1,(P.gate_spec hx).2.1⟩⟩

#print axioms new_valid
end

end Cyclic.Orders.Joint.Response
end
