import OrdersTripletLastFreeze

/-! Insert the initial box and the list from the
mixed return once, with no folding of denominators into the
integer coefficients. -/
noncomputable section
namespace Cyclic.Orders.Joint.Triplet
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx Row slice D)
open Coefficients (chain tag)
open NearFour (Vec Formal)
open NearFour.Exact.Spectral (boxBalls)
open Denom.Exact (IBox)
open Stencil (boxes)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n e d r j b l k s m : ℕ} [NeZero p] {W : Vec d} {U : Vec r}
open Ordered (PrefixErr PrefixOK Bounds)
variable {N K a c : ℕ} {f : ZMod p → Grid p}

section
lemma push {x : ℝ} (h : (boxBalls e W).near n x) (U : Vec r) (he : e ≤ b) :
    (boxBalls b (Fin.append W U)).near n x := by
  obtain ⟨z,hz,hh⟩ := old_mono h he
  refine ⟨Fin.append z 0,?_,?_⟩
  · intro i
    cases i using Fin.addCases with
    | left j => simpa only [Fin.append_left] using hz j
    | right j => simp
  · rw [hh]
    simp [Denom.Exact.ev,Fin.sum_univ_add]

omit [NeZero p] in
theorem push_chain {g : Row k (ZMod p) ℝ} (h : chain (boxBalls e W) k n g)
    (U : Vec r) (he : e ≤ b) :
    chain (boxBalls b (Fin.append W U)) k n g :=
  PrefixOK.combine h (PrefixOK.zero (l:=0) (R:=fun _ : ℝ => True) (E:=(boxBalls e W).near 0)
    trivial ((boxBalls e W).zero 0)) le_rfl (fun a _ => a) (by intro a b c d; rfl)
      (fun _ _ _ _ => trivial) (fun _ _ ha _ => push ha U he)

omit [NeZero p] in
lemma last_tag {g : Row 1 (ZMod p) ℝ}
    (h : Short j e U (fun x => g (Fin.cons x Fin.elim0)))
    (hj : j ≤ N) (he : e ≤ b) (hn : 1 ≤ N) (W : Vec d) :
    tag (boxBalls b (Fin.append W U)) 1 N g := by
  obtain ⟨v,hv⟩ := h
  let u := Batch.widen hj ∘ v
  let t := Function.invFun u
  refine ⟨fun i _ => g (Fin.cons (t i) Fin.elim0),?_⟩
  intro x
  refine ⟨u x,?_⟩
  have hc : v x = v (t (u x)) :=
    Batch.widen_inj hj (Function.invFun_eq (f:=u) (Set.mem_range_self x)).symm
  have hh := (IBox.zero W b).append ((hv _ _ hc).mono he)
  rw [zero_add] at hh
  obtain ⟨z,hz,hu⟩ := hh
  exact ⟨z,fun i => (hz i).trans (Nat.le_mul_of_pos_left _ hn),hu⟩

#print axioms push_chain
#print axioms last_tag
end

/-! Each extension uses the same approximation
lemma with a common reference. First restore the prefix variable
inside each retained difference, then the first variable. -/
section
theorem restore_rows {B : Balls ℝ} {g : Row (k+1) (ZMod p) ℝ}
    (hB : chain B (k+1) N g) (hn : 1 ≤ N) (z : Row k (ZMod p) ℝ)
    (h : eps N ≤ pr (fun x => tag B k N (slice g x - z))) :
    tag B (k+1) (10*N) g := by
  obtain ⟨_,P,_,hp⟩ := Coefficients.chain_succ.mp hB
  exact (Coefficients.tag_bounds B k).atomAt hn (slice g) P hp z h

set_option maxHeartbeats 3500000 in
theorem restore {F : Row 3 (ZMod p) ℝ} (hf : chain (boxBalls e W) 3 n F)
    (hn : 1 ≤ n) (hp : Partial s j k U (slice F))
    (h₁ : n+n ≤ N) (h₂ : s ≤ N) (h₃ : j ≤ N) (h₄ : k ≤ N) (h₅ : e ≤ N) :
    ∃ g, D 3 (10*(10*N)) g ∧ ∀ x, IBox (10*(10*N)+N) (Fin.append W U) (F x - g x) := by
  let B := boxBalls N (Fin.append W U)
  have hF : chain B 3 n F := push_chain hf U h₅
  have hr := (Coefficients.chain_succ.mp hF).1
  obtain ⟨o,ho⟩ := hp
  have hs : tag B 3 (10*(10*N)) F := by
    refine restore_rows ((Coefficients.chain_bounds B 3).mono hF (by omega)) (by omega)
      (slice F o) ((eps_le (by omega : s ≤ 10*N)).trans (ho.trans (Cube.pr_mono ?_)))
    intro a ha
    obtain ⟨c,hc⟩ := ha
    have hg := (Coefficients.chain_bounds B 2).sub (hr a) (hr o)
    refine restore_rows ((Coefficients.chain_bounds B 2).mono hg h₁) (by omega)
      (fun y => c (y 0)) ((eps_le h₂).trans (hc.trans (Cube.pr_mono ?_)))
    intro x hx
    exact last_tag (g:=slice (slice F a - slice F o) x - (fun y => c (y 0))) hx h₃ h₄
      (by omega) W
  obtain ⟨g,hg,hh⟩ := Coefficients.unpack hs
  exact ⟨g,hg,fun x => Walks.from_radius (hh x) Nat.lt_two_pow_self.le⟩

#print axioms restore_rows
#print axioms restore
end

end Cyclic.Orders.Joint.Triplet
end
