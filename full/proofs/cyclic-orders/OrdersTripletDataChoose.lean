import OrdersTripletDataSpace

/-! Keep the comparison, all prefix measurements
and the reference in one structure. Later prefixes may use a
common piece of the same total list. -/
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
open Tests (Ask Value)
open Menu (eval cost)
variable {f : ZMod p → Grid p} {a z : ZMod p} {t u : ℕ}
open Drop (Trio total)
open Tests (First Second Match Good)
variable {A C g : ℕ}
variable {L J H B N : ℕ}

section
structure Prepared (j L J H C : ℕ) (F : Board n e W f) where
  r : ℕ
  priv : Private (L*n) r f
  g : ℕ
  A : ℕ
  R : ℕ
  first : First j g n 0 W priv.V F.key (fun _ => True)
  second : Second first A R
  roles : SetUp F priv second
  z : ZMod p
  input : ∀ x, Witness F priv first x z (J*n)
  labels : tagBits n (L*n) (J*n) j ≤ nameCost j L J*n
  mass : eps (nameCost j L J*n) ≤ pr
    (fun x => eps (nameCost j L J*n) ≤ pr (event roles x z))
  charge : commonCost L J H n+4 ≤ g
  price : commonCost L J H n+5 ≤ A
  initial : 2 ≤ L
  size : R ≤ C*n^3
end

/-! Choose the measurement and label factors before
the requested length H. Only the rank constant and the threshold
then depend on the length. -/
section
set_option maxHeartbeats 4800000 in
theorem prepare (b A : ℕ) (hb : 1 ≤ b) (hA : 1 ≤ A) :
    ∃ L J : ℕ, 2 ≤ L ∧ 1 ≤ J ∧ ∀ H : ℕ,
      ∃ C N : ℕ, 1 ≤ C ∧ ∀ {n t p d e : ℕ} [NeZero p],
        N ≤ n → 2 ≤ t → t ≤ n → n ≤ t^b →
        d*t ≤ A*n^3 → e ≤ n → p ≤ 2^(n^2+1) →
        ∀ {W : Vec d} {f : ZMod p → Grid p} (F : Board n e W f),
          Nonempty (Prepared (8*b+1) L J H C F) := by
  obtain ⟨L,C,N,hL,_,h⟩ := rows A hA
  obtain ⟨J,hJ,hh⟩ := measure (8*b)
  refine ⟨L,J,hL,hJ,?_⟩
  intro H
  let a := rate A C L J H
  obtain ⟨B,K,N',hB,hK,hU⟩ := Tests.prepare b a hb (by unfold a rate;omega)
  rw [show Tests.draws b = 8*b+1 by unfold Tests.draws;omega] at hU
  obtain ⟨N₀,h₀⟩ := Filter.eventually_atTop.1 (NearFour.Extract.eventually_small A 3)
  refine ⟨B*(1+A+account A C),max N (max N' N₀),Nat.mul_pos hB (by omega),?_⟩
  intro n t p d e _ hN ht ht' hn hd he hp W f F
  have hn' := ht.trans ht'
  have hd' : d ≤ A*n^3 := (Nat.le_mul_of_pos_right d (by omega)).trans hd
  obtain ⟨R⟩ := h (le_of_max_le_left hN) hn' hd' he hp F
  obtain ⟨hd₁,hr⟩ := mass hn' ht ht' hd C L J H
  have hs : eps 0 ≤ pr (fun _ : ZMod p => True) := by rw [Cube.pr_true];simp [eps]
  obtain ⟨D,⟨T⟩⟩ := hU (by omega : N' ≤ n) ht ht' hn hd₁ hr F.key _ hs R.V W
  have hl := Nat.mul_le_mul_right n hL
  obtain ⟨M⟩ := setup F R T (by omega)
  obtain ⟨z,hz⟩ := collide M
  obtain ⟨_,hγ,hδ,_⟩ := budget hn' (8*b+1) L J
  have hm := (eps_le hγ).trans (hz.trans (Cube.pr_mono
    (fun x hx => (eps_le hγ).trans hx)))
  have hq := (room hn' hL A C J H).2.1
  have hq' := hq.trans (Nat.mul_le_mul_right n hK)
  have hw : d ≤ 2^(48*n) := hd'.trans ((h₀ n (by omega)).trans
    (Nat.pow_le_pow_right (by decide) (by omega)))
  exact ⟨⟨_,R,a*n,K*n,_,D,T,M,z,fun x => (hh hn' he hp hw F R D x z).some,hδ,
    hm,(Nat.le_succ _).trans hq,hq',hL,rank hn' ht ht' hd C B⟩⟩

#print axioms prepare
end

end Cyclic.Orders.Joint.Triplet
end
