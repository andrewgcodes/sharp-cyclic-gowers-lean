import OrdersMixedClosureAssemble

/-! Choose the horizontal label count first. The
requested word lengths can depend on this count. Both ranks
are cubic because the private generators are quadratic. -/
noncomputable section
namespace Cyclic.Orders.Joint.Mixed
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx)
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Anchor (realZ)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {n p j r m d b l e k : ℕ} [NeZero p]

open Ordered (D Row)
open Stencil (boxes)
open Menu (eval)
variable {Y : ZMod p → Vec r} {W : Vec d} {U : Vec m}
open Walks (Palette)
open Digits (Tuple)
open Tests (Ask TrueAt Value)
open NearFour (Formal)
open NearFour.PairProof (Tags LawAt)
open Drop (Trio)
variable {s t A B C : ℕ} {f : ZMod p → ZMod p → ZMod p → ℝ}

section
def labels (K : ℕ) := 2000*(K+1)
def work (B K L : ℕ) := B+K+4*L+12

lemma early {K : ℕ} (hn : 2 ≤ n) :
    Tests.loss 9 n (K*n) ≤ labels K*n ∧ n*Tests.asks 9 ≤ labels K*n ∧
      9*n+9*n ≤ labels K*n ∧ 1 ≤ labels K := by
  unfold labels Tests.loss Tests.density Tests.asks Tests.sharedCost Tests.refCost Tests.initialCost
  rw [show 2000*(K+1)*n = 2000*(K*n+n) by ring]
  omega

lemma late {K L : ℕ} (hn : 2 ≤ n) (hd : d ≤ B*n^3) :
    price n (K*n) (4*(L*n))+5 ≤ work B K L*n ∧ d ≤ work B K L*n^3 ∧
    K*n*n ≤ work B K L*n^3 ∧ 1 ≤ work B K L := by
  have hb : B ≤ work B K L := by unfold work;omega
  have hk : K ≤ work B K L := by unfold work;omega
  refine ⟨?_,hd.trans (Nat.mul_le_mul_right _ hb),?_,by unfold work;omega⟩
  · unfold price work
    simp only [add_mul,mul_assoc]
    omega
  rw [mul_assoc,← sq]
  exact Nat.mul_le_mul hk (Nat.pow_le_pow_right (by omega) (by decide))

lemma capacity {K L : ℕ} (hn : 2 ≤ n) (hd : d ≤ B*n^3) :
    L*(1+d+K*n*n*n) ≤ L*(1+B+K)*n^3 := by
  rw [mul_assoc L (1+B+K)]
  apply Nat.mul_le_mul_left
  rw [add_mul,add_mul,one_mul,show K*n*n*n = K*n^3 by ring]
  exact Nat.add_le_add (Nat.add_le_add (Nat.one_le_pow _ _ (by omega)) hd) le_rfl

#print axioms early
#print axioms late
#print axioms capacity
end

/-! An unconditional three-role word test for the
mixed family. The admissible suffix differences retain a joint
partition independent of the input and of the words. -/
section
theorem build (B : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ L : ℕ,
    ∃ N C : ℕ, 1 ≤ C ∧ ∀ {n p d e : ℕ} [NeZero p], N ≤ n → 2 ≤ n →
    d ≤ B*n^3 → e ≤ n → p ≤ 2^(n^2+1) →
    ∀ {W : Vec d} {f : ZMod p → ZMod p → ZMod p → ℝ}, Family n e W f →
      ∃ (q r u : ℕ) (T : ZMod p → Fin r → ℤ), 1 ≤ q ∧ q ≤ 2^(K*n) ∧ u ≤ C*n^3 ∧
        Tuple (labels K*n) T ∧
        Nonempty (Checks (L*n) n (labels K*n) ((K*n+n)*Tests.asks 9) u (scale q f) (Meet.lift T)) := by
  obtain ⟨K,hK,h⟩ := private_rows
  refine ⟨K,hK,?_⟩
  intro L
  obtain ⟨C,H,N,hC,hH,h'⟩ := Tests.prepare 1 (work B K L) le_rfl (by unfold work;omega)
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.1 (NearFour.Extract.eventually_small B 4)
  refine ⟨max M N,C*(1+B+K),Nat.mul_pos hC (by omega),?_⟩
  intro n p d e _ hN hn hd he hp W f F
  have hd' : n*d ≤ 2^(48*n) := by
    apply (Nat.mul_le_mul_left n hd).trans
    rw [show n*(B*n^3)=B*n^4 by ring]
    exact (hM n (le_of_max_le_left hN)).trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨R⟩ := h hn he hp hd' F.row
  obtain ⟨h₁,h₂,h₃,_⟩ := early (K:=K) hn
  obtain ⟨hk,hw,hr,_⟩ := late (K:=K) (L:=L) hn hd
  obtain ⟨D,⟨T⟩⟩ := h' (le_of_max_le_right hN) hn le_rfl (by simp) hw hr F.key R.S R.mass R.V W
  have hA := hk.trans (Nat.mul_le_mul_right n hH)
  obtain ⟨r,Z,hZ,hT⟩ := apply_tests F R T he h₁ h₂ (l:=L*n) (by omega) hA
  exact ⟨R.q,r,_,Z,R.pos,R.bound,capacity hn hd,hZ.mono h₃,hT⟩

#print axioms build
end

end Cyclic.Orders.Joint.Mixed
end
