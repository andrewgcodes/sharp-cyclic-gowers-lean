import OrdersRectAxis

/-! Application to the three unary controls from the rank drop. -/
noncomputable section
namespace Cyclic.Orders.Rect
open Ordered Sharp
open Cube (pr)
set_option autoImplicit false

variable {H U Z V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup U] [Module ℚ U]
  [AddCommGroup Z] [Module ℚ Z] [AddCommGroup V] [Module ℚ V] {m r n d : ℕ}
  {T : Tab m r H U} {A : H → Prop} {M : H → U →ₗ[ℚ] V}
  (g : Drop.Controls Z n d T A M)

def tests : Tests (Box H) H (Others H) U Z (Five Z) :=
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

lemma equation {a b c : H} (hp : g.P (a,b,c)) (v : U)
    (L : V →ₗ[ℚ] V) (hL : g.W (a+b+c) ≤ L.ker) :
    L (g.J1 (a,b,c) v) + L (g.J2 (a,b,c) v) + L (g.J3 (a,b,c) v) =
      L (M a v) + L (M b v) + L (M c v) - L (g.ref (a+b+c) v) := by
  have h := LinearMap.mem_ker.mp (hL (g.rem _ _ _ hp v))
  simp only [LinearMap.sub_apply,LinearMap.add_apply,map_sub,map_add] at h
  rw [sub_sub,sub_sub,sub_eq_zero] at h
  rw [add_assoc]
  exact h.symm

lemma first_aligned : aligned g.P M g.ref g.W g.J1 g.C1 g.C2 g.C3 := by
  intro a b c h
  refine ⟨g.ker1 _ _ _ h,?_⟩
  intro v hb hc L hL
  have e := equation g h v L hL
  rwa [LinearMap.mem_ker.mp (g.ker2 _ _ _ h hb),LinearMap.mem_ker.mp (g.ker3 _ _ _ h hc),
    map_zero,add_zero,add_zero] at e

lemma second_aligned :
    aligned (g.P ∘ rot.symm) M g.ref g.W (g.J2 ∘ rot.symm) g.C2 g.C3 g.C1 := by
  intro a b c h
  change g.P (c,a,b) at h
  refine ⟨g.ker2 _ _ _ h,?_⟩
  intro v hb hc L hL
  have ht : c+a+b = a+b+c := by abel
  have e := equation g h v L (by rw [ht]; exact hL)
  rw [LinearMap.mem_ker.mp (g.ker3 _ _ _ h hb),LinearMap.mem_ker.mp (g.ker1 _ _ _ h hc),
    map_zero,zero_add,add_zero,ht,add_assoc,add_comm (L (M c v))] at e
  exact e

lemma third_aligned :
    aligned (g.P ∘ rot) M g.ref g.W (g.J3 ∘ rot) g.C3 g.C1 g.C2 := by
  intro a b c h
  change g.P (b,c,a) at h
  refine ⟨g.ker3 _ _ _ h,?_⟩
  intro v hb hc L hL
  have ht : b+c+a = a+b+c := by abel
  have e := equation g h v L (by rw [ht]; exact hL)
  rw [LinearMap.mem_ker.mp (g.ker1 _ _ _ h hb),LinearMap.mem_ker.mp (g.ker2 _ _ _ h hc),
    map_zero,zero_add,zero_add,ht,add_comm _ (L (M a v)),← add_assoc] at e
  exact e

def budget (m : ℕ) := Tests.price m * 64
lemma budget_pos (m : ℕ) : 1 ≤ budget m :=
  (Tests.price_pos m).trans (Nat.le_mul_of_pos_right _ (by decide))

theorem ready (hn : 2 ≤ n) (hT : B m r n T) :
    ∃ G : Tab m r H U, B m r (budget m*n) G ∧ E m r (budget m*n) (T-G) ∧
      eps (budget m*n) ≤ pr (fun w : (Fin m → H) × Box H =>
        allCorners g.P w.2 ∧ (tests g).hit V (budget m*n) (G w.1) w.2) := by
  have h₁ : n ≤ 64*n := Nat.le_mul_of_pos_left _ (by decide)
  have h₂ : eps (64*n) ≤ pr (allCorners g.P) := by
    rw [Nat.mul_comm,eps_pow]
    exact (pow_le_pow_left₀ (eps_pos _).le g.pop _).trans (simultaneous g.P)
  rw [budget,mul_assoc]
  exact (tests g).prepare V T (hT.mono h₁) (by omega) (allCorners g.P) h₂
    (fun x _ => tests_cheap g x)

#print axioms ready
end Cyclic.Orders.Rect
end
