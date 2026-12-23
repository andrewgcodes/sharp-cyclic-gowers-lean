import OrdersOrderedMetricBudget
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Ordered
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false

variable {H U V W : Type} {m r n j l L K : ℕ}

namespace Cut
open Counting
variable [AddCommGroup V] [Module ℚ V]

def tailLinear (a : Op H EndTag r n) : Row r H V →ₗ[ℚ] Row r H V where
  toFun := run (keep V) a
  map_add' F G := by
    have h := run_sub (keep V) (fun _ _ _ _ => rfl) a (F+G) G
    rw [add_sub_cancel_right] at h
    exact (eq_sub_iff_add_eq.mp h).symm
  map_smul' c F := by
    exact (run_map (keep V) (keep V) (fun v => c • v)
      (fun x y => smul_sub c x y) (fun _ _ _ => rfl) a F).symm

theorem bottom_eval (a : Last H r n) (F : H → Row r H V) :
    bottom H V r n a F = fun x => tailLinear a.2 (F x - F (a.1.ref x)) := by
  funext x z
  exact congrFun (run_map (keep (H → V)) (keep V) (fun f => f x)
    (fun _ _ => rfl) (fun _ _ _ => rfl) a.2 (axial a.1 F)) z

variable [AddCommGroup H]
omit [Module ℚ V] in
theorem anchor_regular (a : Anchor H n) (F : H → V) :
    Regular (n+n+n) (fun x => F (a.ref x)) := by
  have hsize : size (Ordered.Idx n × Ordered.Idx n × Ordered.Idx n) ≤ 2^(n+n+n) := by
    rw [size_prod,size_prod,idx_size',← pow_add,← pow_add,add_assoc]
  obtain ⟨d,hd⟩ := decode hsize
  refine ⟨fun i => F (a.pick (d i).1) + F (a.pick (d i).2.1) - F (a.pick (d i).2.2),
    fun t u => ?_⟩
  obtain ⟨i,hi⟩ := hd (a.key t,a.key u,a.key (t+u))
  exact ⟨i,by simp only [hi,Anchor.ref]⟩

theorem anchor_short (a : Anchor H n) {F : H → V} (hf : ShortX L n F) :
    ShortX L (n+n+n) (fun x => F (a.ref x)) := by
  obtain ⟨d,hd,Y,M,hY,hy,he⟩ := hf
  exact ⟨d,hd,_,M,anchor_regular a Y,fun _ => hy _,fun _ => he _⟩

omit [AddCommGroup H] [Module ℚ V] in
theorem chainBudget (C : Balls V) : Budget (fun _ _ _ => True) C.near :=
  ⟨fun _ _ _ => trivial,fun _ _ => trivial,fun _ _ => trivial,bounds C⟩

omit [Module ℚ V] in
theorem tail_ok {C : Balls V} (a : Op H EndTag r n)
    {F : Row r H V} (hf : chain C r n F) :
    chain C r (8^r*n) (run (keep V) a F) := by
  have hh := run_ok (L := 0) (chainBudget C) (keep V) (le_refl 1)
    (fun _ _ _ => trivial) (fun _ _ u => by rw [show u - keep V _ _ u = 0 from sub_self _];exact C.zero _)
    a hf
  rw [one_mul] at hh
  exact hh

theorem bottom_ok {C : Balls V} (a : Last H r n)
    {F : H → Row r H V} (hf : Base r n L (C.near n) F) :
    Base r (8^(r+1)*n) (8^(r+1)*L) (C.near (8^(r+1)*n)) (bottom H V r n a F) := by
  have he (k : ℕ) : 8^(r+1)*k = 8*(8^r*k) := by ring
  have hl (k : ℕ) : k ≤ 8^r*k := Nat.le_mul_of_pos_left k (by positivity)
  constructor
  · rw [bottom_eval]
    exact ((hf.1.sub (anchor_short a.1 hf.1)).map (tailLinear a.2)).mono
      (by rw [he]; have := hl n; omega) (by rw [he]; have := hl L; omega)
  · let D := (pointBalls H C).scaled 2
    have hx : chain D r n (axial a.1 F) := by
      refine liftOK hf.2 le_rfl (fun v x => v x - v (a.1.ref x)) ?_
        (fun _ _ => trivial) ?_
      · intro x y;funext t;simp only [Pi.sub_apply];abel
      · intro v hv x
        change C.near (2*n) (v x - v (a.1.ref x))
        rw [two_mul]
        exact C.minus (hv x) (hv _)
    have ht := tail_ok (C := D) a.2 hx
    refine liftOK ht (by rw [he]; omega) id (fun _ _ => rfl) (fun _ _ => trivial) ?_
    intro v hv x
    exact C.mono (by rw [he];omega : 2*(8^r*n) ≤ 8^(r+1)*n) (hv x)

omit [AddCommGroup H] [Module ℚ V] in
theorem bottom_err (C : Balls V) (r : ℕ) :
    Bounds (fun n (f : H → Row r H V) => Err 0 r n (C.near n) (fun _ => f)) :=
  ⟨fun _ => Err.zero (C.zero _),fun h hn => h.mono hn (fun _ => C.mono hn),
    fun h g => h.add g (fun _ _ => C.triangle),fun h g => h.sub g (fun _ _ => C.minus)⟩

theorem baseBudget (C : Balls V) (r : ℕ) : Budget (fun n L => Base (H := H) r n L (C.near n))
    (fun n f => Err 0 r n (C.near n) (fun _ => f)) where
  mono h hn hL := h.mono hn hL (fun _ => C.mono hn)
  add h g := h.add g (fun _ _ => C.triangle)
  sub h g := h.sub g (fun _ _ => C.minus)
  err := bottom_err C r

theorem regular {C : Balls V} (a : Split H m r n) {F : Tab m r H V}
    (hf : Table m r n L (C.near n) F) :
    Table m r (diffCost m r*n) (diffCost m r*L) (C.near (diffCost m r*n)) (applyTo a F) := by
  have hh := run_ok (baseBudget (H := H) C r) (bottom H V r)
    (Nat.one_le_pow _ _ (by decide : 0 < 8) : 1 ≤ 8^(r+1)) (fun a _ h => bottom_ok a h)
    (fun k b u => Err.of_exact (E_zero.mpr ((bottom_discard b u).mono
      (Nat.mul_le_mul_right _ (by
        exact (Nat.pow_le_pow_left (by decide : 2 ≤ 8) r).trans
          (Nat.pow_le_pow_right (by decide) (Nat.le_succ r)))))) (C.zero _)) a hf
  rw [← pow_add,show r+1+m = m+r+1 by omega] at hh
  exact hh

end Cut
end Cyclic.Orders.Coefficients
end
