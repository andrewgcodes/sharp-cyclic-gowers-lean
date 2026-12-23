import OrdersRectMetricPrefix
import OrdersRectMetricAxis
import OrdersDropMetricDefs

/-! The three orientations of the same comparison data. -/
noncomputable section
namespace Cyclic.Orders.Rect.Metric
open Ordered Sharp Coefficients
open Cube (pr pr_mono)
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  {m r n d L t : ℕ} {T : Tab m r H (Q d)} {A : Finset V}
  {S : H → Prop} {M : H → Mat d V} {C : Balls V}
  (g : Drop.Metric.Controls C A t n L T S M)

def tests : Tests (Box H) H (Others H) (Q d) (Q d) (Five (Q d)) :=
  ⟨axis (Equiv.refl _) Prod.fst g.C1 g.C2 g.C3,
   axis rot (fun s => s.2.1) g.C2 g.C3 g.C1,
   axis rot.symm (fun s => s.2.2) g.C3 g.C1 g.C2⟩

lemma tests_cheap (x : Box H) :
    E m r (64*n) (fun p y z => (tests g).stack x (T p y z)) := by
  have h₁ := axis_cheap (Equiv.refl _) Prod.fst (T := T) (C := g.C1) (A := g.C2)
    (B := g.C3) g.cheap1 g.cheap2 g.cheap3 x
  have h₂ := axis_cheap rot (fun s => s.2.1) (T := T) (C := g.C2) (A := g.C3)
    (B := g.C1) g.cheap2 g.cheap3 g.cheap1 x
  have h₃ := axis_cheap rot.symm (fun s => s.2.2) (T := T) (C := g.C3) (A := g.C1)
    (B := g.C2) g.cheap3 g.cheap1 g.cheap2 x
  exact (h₁.prod (h₂.prod h₃)).mono (by omega)

def rem (y : Tri H) :=
  M y.1 + M y.2.1 + M y.2.2 - g.ref (y.1+y.2.1+y.2.2) - g.J1 y - g.J2 y - g.J3 y

lemma first_aligned : Aligned g.P M g.ref (rem g) g.J1 g.C1 g.C2 g.C3 := by
  intro a b c h
  refine ⟨g.ker1 _ _ _ h,?_⟩
  intro v hb hc
  simp only [rem,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.mem_ker.mp (g.ker2 _ _ _ h hb),
    LinearMap.mem_ker.mp (g.ker3 _ _ _ h hc)]
  abel

lemma second_aligned :
    Aligned (g.P ∘ rot.symm) M g.ref (rem g ∘ rot.symm) (g.J2 ∘ rot.symm) g.C2 g.C3 g.C1 := by
  intro a b c h
  change g.P (c,a,b) at h
  refine ⟨g.ker2 _ _ _ h,?_⟩
  intro v hb hc
  change g.J2 (c,a,b) v + rem g (c,a,b) v = _
  have ht : c+a+b = a+b+c := by abel
  simp only [rem,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.mem_ker.mp (g.ker3 _ _ _ h hb),
    LinearMap.mem_ker.mp (g.ker1 _ _ _ h hc),ht]
  abel

lemma third_aligned :
    Aligned (g.P ∘ rot) M g.ref (rem g ∘ rot) (g.J3 ∘ rot) g.C3 g.C1 g.C2 := by
  intro a b c h
  change g.P (b,c,a) at h
  refine ⟨g.ker3 _ _ _ h,?_⟩
  intro v hb hc
  change g.J3 (b,c,a) v + rem g (b,c,a) v = _
  have ht : b+c+a = a+b+c := by abel
  simp only [rem,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.mem_ker.mp (g.ker1 _ _ _ h hb),
    LinearMap.mem_ker.mp (g.ker2 _ _ _ h hc),ht]
  abel

def rate (m n : ℕ) := 2*(2^m*(64*n))
def bits (m L : ℕ) := 3^m*L
lemma bits_ge (m L : ℕ) : L ≤ bits m L := Nat.le_mul_of_pos_left _ (by positivity)

theorem ready (hC : Short.Lift.Stable C) (hn : 2 ≤ n) (hL : 2 ≤ L) (hd : d ≤ L)
    (hT : Coefficients.Code m r n L T) :
    ∃ G : Tab m r H (Q d),
      Coefficients.Code m r (7*rowTags (rate m n)) (bits m L+bits m L+1) G ∧
      E m r (rowTags (rate m n)) (T-G) ∧
      eps (rowTags (rate m n)) ≤ pr (fun w : (Fin m → H) × Box H =>
        allCorners g.P w.2 ∧ Hit C t (bits m L) (rate m n) (tests g) (G w.1) w.2) := by
  have h₁ : n ≤ 64*n := Nat.le_mul_of_pos_left _ (by decide)
  have h₂ : eps (64*n) ≤ pr (allCorners g.P) := by
    rw [Nat.mul_comm,eps_pow]
    exact (pow_le_pow_left₀ (eps_pos _).le g.pop _).trans (simultaneous g.P)
  obtain ⟨F,hF,he,hp⟩ := code_difference (code_mono hT h₁ le_rfl) hL
    (allCorners g.P) h₂ (tests g).stack (fun x _ => tests_cheap g x)
  obtain ⟨G,hG,hge,hg⟩ := restore hC t (tests g) F hF
    (by change 0 < 2^m*(64*n); positivity) (hL.trans (bits_ge m L))
    (hd.trans (bits_ge m L)) (allCorners g.P) hp
  refine ⟨G,hG,?_,(eps_le ?_).trans hg⟩
  · have h := he.sub hge
    rw [sub_sub_sub_cancel_right,zero_add] at h
    exact h
  · unfold rowTags rate; omega

#print axioms ready
end Cyclic.Orders.Rect.Metric
end
