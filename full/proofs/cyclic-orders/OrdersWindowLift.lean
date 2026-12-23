import OrdersWindowHalf

/-! Exact preservation of equal sums on the retained
half of each cyclic coordinate, even for repeated indices. -/
noncomputable section
namespace Cyclic.Orders.Joint.Window
open Finset Sharp
open Cube (pr pr_mono pr_range pr_congr pr_pair pr_pair_rev)
open Counting (size)
open scoped Classical BigOperators
set_option autoImplicit false
variable {X Z I V : Type} [Fintype X] [Fintype I] [Fintype Z] [Fintype V]
    [Nonempty X] [Nonempty I] [Nonempty Z] {n t k s : ℕ} {r α : ℝ}



open NearFour.Sweep (site)
variable {p m : ℕ} [Fact (Nat.Prime p)] [NeZero m]

def act (z : Corners.Triple p × Corners.Triple p) (x : Corners.Triple (2*m)) : Corners.Triple p :=
  fun a => z.1 a + ((x a).val:ZMod p)*z.2 a

omit [NeZero m] in
lemma act_index (z : Corners.Triple p × Corners.Triple p) (i : Mesh m) : act z (index i) = draw z i := by
  funext a
  simp only [act,index,draw,site,ZMod.val_natCast_of_lt (show (i a).val < 2*m by
    have := (i a).isLt;omega)]

omit [NeZero m] in
lemma index_sum {x y u v : Fin m}
    (he : (x.val : ZMod (2*m)) + y.val = u.val + v.val) :
    x.val + y.val = u.val + v.val := by
  rw [← Nat.cast_add,← Nat.cast_add] at he
  have hh := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (show x.val + y.val < 2*m by omega),
    ZMod.val_natCast_of_lt (show u.val + v.val < 2*m by omega)] at hh
  exact hh

omit [NeZero m] in
lemma preserve (z : Corners.Triple p × Corners.Triple p) (A : Mesh m → Prop)
    {x y u v : Corners.Triple (2*m)} (hx : image A x) (hy : image A y)
    (hu : image A u) (hv : image A v)
    (a : Fin 3) (he : x a + y a = u a + v a) :
    act z x a + act z y a = act z u a + act z v a := by
  obtain ⟨i,_,rfl⟩ := hx
  obtain ⟨j,_,rfl⟩ := hy
  obtain ⟨l,_,rfl⟩ := hu
  obtain ⟨q,_,rfl⟩ := hv
  have h := index_sum (x:=i a) (y:=j a) (u:=l a) (v:=q a) he
  simp only [act_index,draw,site]
  have hc := congrArg (fun n : ℕ => (n:ZMod p)) h
  simp only [Nat.cast_add] at hc
  linear_combination z.2 a * hc

#print axioms preserve
end Cyclic.Orders.Joint.Window
end
