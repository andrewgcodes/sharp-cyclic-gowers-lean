import OrdersOrderedMetricShort
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Ordered
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false

variable {H U V W : Type} {m r n j l L K : ℕ}

variable [AddCommGroup H] [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]
variable {Q R S : V → Prop} {F G : Tab m r H V}

theorem table_zero {F : Tab 0 r H V} : Table 0 r n L Q F ↔ Base r n L Q (F Fin.elim0) :=
  Iff.rfl

theorem table_succ {F : Tab (m+1) r H V} : Table (m+1) r n L Q F ↔
    (∀ t, Table m r n L Q (slice F t)) ∧
      ∃ P : Ordered.Idx n → Tab m r H V, (∀ i, Table m r n L Q (P i)) ∧
        ∀ t u, ∃ i, Err m r n Q (slice F t + slice F u - slice F (t+u) - P i) := by
  simp only [Table,PrefixOK,← err_prefix]

theorem Table.zero (hq : Q 0) : Table m r n L Q (0 : Tab m r H V) :=
  PrefixOK.zero (Base.zero hq) (Err.zero hq)

theorem Table.mono (hf : Table m r n L Q F) (hn : n ≤ j) (hL : L ≤ K)
    (hq : ∀ x, Q x → R x) : Table m r j K R F :=
  liftOK hf hn id (fun _ _ => rfl) (fun _ h => Base.mono h hn hL hq)
    (fun _ h => Err.mono h hn hq)

theorem Table.add (hf : Table m r n L Q F) (hg : Table m r j K R G)
    (h : ∀ x y, Q x → R y → S (x+y)) : Table m r (n+j) (L+K) S (F+G) :=
  PrefixOK.combine hf hg le_rfl (· + ·) (by intro a b c d;dsimp only;abel)
    (fun _ _ ha hb => Base.add ha hb h) (fun _ _ ha hb => Err.add ha hb h)

theorem Table.sub (hf : Table m r n L Q F) (hg : Table m r j K R G)
    (h : ∀ x y, Q x → R y → S (x-y)) : Table m r (n+j) (L+K) S (F-G) :=
  PrefixOK.combine hf hg le_rfl (· - ·) (by intro a b c d;dsimp only;abel)
    (fun _ _ ha hb => Base.sub ha hb h) (fun _ _ ha hb => Err.sub ha hb h)

theorem Table.map {P : U → Prop} (hf : Table m r n L Q F) (A : V →ₗ[ℚ] U)
    (h : ∀ v, Q v → P (A v)) : Table m r n L P (fun p x z => A (F p x z)) :=
  liftOK hf le_rfl (fun g x z => A (g x z))
    (fun _ _ => funext fun _ => funext fun _ => map_sub _ _ _)
    (fun _ ha => Base.map ha A h) (fun _ ha => Err.map ha A h)

theorem Table.slice {F : Tab (m+1) r H V} (hf : Table (m+1) r n L Q F) (t : H) :
    Table m r n L Q (Ordered.slice F t) := (table_succ.mp hf).1 t

theorem Table.base (hf : Table m r n L Q F) (p : Fin m → H) : Base r n L Q (F p) := by
  induction m with
  | zero =>
    rw [Subsingleton.elim p Fin.elim0]
    exact table_zero.mp hf
  | succ m ih =>
    have hh := ih (hf.slice (p 0)) (Fin.tail p)
    rwa [Ordered.slice, Fin.cons_self_tail] at hh

theorem table_bounds (C : Balls V) (m r L : ℕ) :
    Bounds (fun n => Table (H := H) m r n (n*L) (C.near n)) where
  zero _ := Table.zero (C.zero _)
  mono h hn := Table.mono h hn (Nat.mul_le_mul_right _ hn) (fun _ => C.mono hn)
  add h g := by rw [add_mul]; exact Table.add h g (fun _ _ => C.triangle)
  sub h g := by rw [add_mul]; exact Table.sub h g (fun _ _ => C.minus)

variable [Fintype H] {C : Balls V}

theorem Table.atom {F : Tab (m+1) r H V} (hn : 1 ≤ n)
    (hF : Table (m+1) r n L (C.near n) F)
    (h : eps n ≤ pr (fun t => Err m r n (C.near n) (Ordered.slice F t))) :
    Err (m+1) r (10*n) (C.near (10*n)) F := by
  obtain ⟨_,P,_,hp⟩ := table_succ.mp hF
  exact err_succ.mpr ((err_bounds C m r).atom hn (Ordered.slice F) P hp h)

theorem Table.extend (hn : 1 ≤ n) (S : H → Prop) (F : H → Tab m r H V)
    (hF : ∀ t, S t → Table m r n (n*L) (C.near n) (F t))
    (h : eps n ≤ pr (fun q : H × H × H => S q.1 ∧ S q.2.1 ∧ S q.2.2 ∧
      S (q.1+q.2.1-q.2.2) ∧ Err m r n (C.near n)
        (F q.1+F q.2.1-F q.2.2-F (q.1+q.2.1-q.2.2)))) :
    ∃ G : Tab (m+1) r H V, Table (m+1) r (extendCost*n) (extendCost*n*L) (C.near (extendCost*n)) G ∧
      eps (extendCost*n) ≤ pr (fun t => S t ∧ Ordered.slice G t = F t) ∧
      ∀ t, ∃ p q a, S p ∧ S q ∧ S a ∧ Ordered.slice G t = F p - F q + F a := by
  obtain ⟨G,hg,hp,ha,hw⟩ := (table_bounds C m r L).extend (err_bounds C m r) hn S F hF
    ((err_bounds C m r).episodes S F h)
  exact ⟨glue G,table_succ.mpr (by simp only [slice_glue];exact ⟨hg,hp⟩),
    by simp only [slice_glue];exact ha,by simp only [slice_glue];exact hw⟩

end Cyclic.Orders.Coefficients
end
