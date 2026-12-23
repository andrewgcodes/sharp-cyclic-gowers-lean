import OrdersLowerFillLaw

/-! Integrate each argument in order, keeping the preceding arguments
fixed at basis elements. To verify a later slot, apply the first tree
to the disjoint interchange identity. Its exact recovery formula leaves
precisely the basis corrections supplied by induction. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Primitive
open Function Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {b n N D T : ℕ} {V : Type} [AddCommGroup V] {B : Balls V}

def Fits (B : Balls V) (D N : ℕ) (R : Table b (n+1) V) (P : Table b n V) : Prop :=
  ∀ x i a c, Row N x → Box N a → Box N c →
    B.near D (delta (fun z => P (update x i z)) a c - pairAt R x i a c)

def firstPair (R : Table b (n+2) V) (x : Args b n) : Pair (L b) V :=
  fun a c => R (push a (push c x))

def extend (R : Table b (n+2) V) (J : Tree b V) (P : Fin b → Table b n V) :
    Table b (n+1) V :=
  fun x => J (x 0) (firstPair R (Fin.tail x)) + ∑ j, x 0 j • P j (Fin.tail x)

variable {R : Table b (n+2) V} {J : Tree b V} {P : Fin b → Table b n V}

lemma extend_head (h : Rule B D (N+2) R) (hj : Solver B N univ J)
    {x : Args b n} (hx : Row N x) {a c : L b} (ha : Box N a) (hc : Box N c) :
    B.near (price b N * D)
      (delta (fun z => extend R J P (push z x)) a c - firstPair R x a c) := by
  have hs : Sym (firstPair R x) := fun i j => h.sym.first _ _ _
  have ht : Assoc B D (Box (N+2)) (firstPair R x) := by
    have e := h.coc (push 0 x) 0 (box_cons box_zero (hx.up (by omega)))
    intro u v w hu hv hw
    simpa only [assoc,pairAt,update_push_zero,firstPair] using e u v w hu hv hw
  have he := hj.solve hs ht a c ha hc
  rw [card_univ,Fintype.card_fin,proj_full,proj_full] at he
  refine change_near he ?_
  simp only [delta,extend,push_zero,tail_push,Pi.add_apply,add_smul,sum_add_distrib]
  abel

def line (R : Table b (n+2) V) (x : Args b n) (i : Fin n) (a c z : L b) :=
  R (push a (push z (update x i c)))

lemma correction (h : Rule B D (N+2) R) (hj : Solver B N univ J)
    {x : Args b n} (hx : Row N x) (i : Fin n)
    {z a c : L b} (hz : Box N z) (ha : Box N a) (hc : Box N c) :
    B.near (price b N * (D+D))
      (delta (fun s => J z (firstPair R (update x i s))) a c -
        (line R x i a c z - ∑ j, z j • line R x i a c (axis j 1))) := by
  let E := delta (fun s => firstPair R (update x i s)) a c - delta (line R x i a c)
  have he : Local B (D+D) N E := by
    intro u v hu hv
    have e := h.interchange x i (hx.up (by omega)) (hu.up (by omega)) (hv.up (by omega))
      (ha.up (by omega)) (hc.up (by omega))
    have hl (w : L b) : line R x i a c w = R (push a (push c (update x i w))) :=
      (h.sym.freeze a).pair x i w c
    simpa only [E,delta,Pi.sub_apply,firstPair,hl] using e
  have eq := hj.small he _ hz
  simp only [E,delta,map_sub,card_univ,Fintype.card_fin] at eq
  have hh := hj.recover (line R x i a c) z
  rw [proj_full] at hh
  rw [hh] at eq
  exact eq

variable [Module ℚ V] (hB : Short.Lift.Stable B)
include hB

lemma extend_tail (h : Rule B D (N+2) R) (hj : Solver B N univ J)
    (hp : ∀ j, Fits B T N (fun x => R (push (axis j 1) x)) (P j))
    {x : Args b n} (hx : Row N x) (i : Fin n)
    {z a c : L b} (hz : Box N z) (ha : Box N a) (hc : Box N c) :
    B.near (price b N * (D+D) + b*T)
      (delta (fun w => extend R J P (push z (update x i w))) a c - line R x i a c z) := by
  have he (j : Fin b) : B.near T (z j • (delta (fun w => P j (update x i w)) a c -
      line R x i a c (axis j 1))) := by
    apply near_scale hB
    have q := hp j x i a c hx ha hc
    simp only [pairAt] at q
    rw [h.sym.first] at q
    exact q
  have hsum := near_sum univ _ (fun j _ => he j)
  rw [card_univ,Fintype.card_fin] at hsum
  refine change_near (B.triangle (correction h hj hx i hz ha hc) hsum) ?_
  simp only [delta,extend,push_zero,tail_push,smul_sub,sum_sub_distrib]
  abel

def work (b N : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => price b N * 2 + b * work b N n

theorem integrate {n : ℕ} {R : Table b (n+1) V} (h : Rule B D (N+2) R) :
    ∃ P, Fits B (work b N n * D) N R P := by
  induction n with
  | zero => exact ⟨0,fun _ i => Fin.elim0 i⟩
  | succ n ih =>
    choose P hp using fun j => ih (h.freeze (basis_box j))
    obtain ⟨J,hj⟩ := solver hB b N
    refine ⟨extend R J P,?_⟩
    intro x i a c hx ha hc
    obtain ⟨z,y,rfl⟩ : ∃ z y, x = push z y := ⟨_,_,(push_tail x).symm⟩
    have hz : Box N z := hx 0
    have hy : Row N y := by simpa only [tail_push] using hx.tail
    cases i using Fin.cases with
    | zero =>
      simp only [pairAt,update_push_zero]
      refine B.mono ?_ (extend_head (P := P) h hj hy ha hc)
      rw [work]
      exact Nat.mul_le_mul_right _ (by omega)
    | succ i =>
      simp only [pairAt,update_push_succ]
      refine B.mono ?_ (extend_tail hB h hj hp hy i hz ha hc)
      rw [work]
      exact le_of_eq (by ring)

#print axioms correction
#print axioms integrate
end Cyclic.Orders.Agreement.Primitive
end
