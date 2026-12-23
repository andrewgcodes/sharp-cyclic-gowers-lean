import OrdersDropNearFourTransport

/-! Apply the finite-group capacity bound on a grid chosen after the real
columns. A fixed inflation of the dyadic scale handles all small inputs. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Module Sharp Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
namespace Extract

variable {A b d d₀ n t K : ℕ}

lemma size (hd : d ≤ A*n) (hw : d₀ ≤ A*n*t) (ht : t ≤ n) (hn : 1 ≤ n) :
    1+d₀+d*t ≤ (1+A+A)*n^2 := by
  have h₁ := Nat.mul_le_mul hd ht
  have h₂ := hw.trans (Nat.mul_le_mul_left (A*n) ht)
  have h₃ : 1 ≤ n^2 := Nat.one_le_pow _ _ hn
  nlinarith only [h₁,h₂,h₃]

lemma inflate (E : ℕ) : 1+d₀+d*((E+1)*t) ≤ (E+1)*(1+d₀+d*t) := by
  nlinarith only [Nat.zero_le E, Nat.zero_le (E*d₀)]

lemma sharpOf (hb : 1 ≤ b) (h : Capacity b) (hw : DualWidths) : SharpCapacity b := by
  intro A ha
  obtain ⟨C,_,hC⟩ := h A ha
  obtain ⟨K,N,hK⟩ := extract hw (1+A+A) C
  let c := K*(N+1)+(N+1)^b+1
  refine ⟨c,by unfold c; omega,?_⟩
  intro t ht I _ _ d d₀ hd hw P W
  let T := (N+1)*t
  let n := T^b
  have htT : t ≤ T := Nat.le_mul_of_pos_left _ (Nat.succ_pos N)
  have hT := ht.trans htT
  have htn : T ≤ n := Nat.le_self_pow (by omega) _
  have hn : N ≤ n := (Nat.le_succ N).trans
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < t)).trans htn)
  have hi : t^b ≤ n := Nat.pow_le_pow_left htT _
  have hdn := hd.trans (Nat.mul_le_mul_left A hi)
  have hwn := hw.trans (Nat.mul_le_mul (Nat.mul_le_mul_left A hi) htT)
  have hr := size hdn hwn htn (by omega)
  obtain ⟨m,L,Q,U,hL,hQ,hU⟩ := integer_model P W
  obtain ⟨p,hp,hp'⟩ := modulus Q U n (A*n)
  let : NeZero p := ⟨hp.ne'⟩
  obtain ⟨Z,S,hH,hv,hs⟩ := hC T hT hdn hwn (fun i j => red p (Q i j)) (fun j => red p (U j))
  obtain ⟨k,Y,hk,hY⟩ := hK n hn _ (by omega) hr Z hH L
  refine ⟨k,Y,hk.trans ?_,hs.trans (Cube.pr_mono ?_)⟩
  · have hc : K*(N+1) ≤ c := by unfold c; omega
    rw [show T = (N+1)*t from rfl]
    exact (Nat.mul_le_mul_left K (inflate N)).trans
      ((mul_assoc K (N+1) _).symm.le.trans (Nat.mul_le_mul_right _ hc))
  · intro j hj v hv'
    have hle : A*t^b ≤ A*n := Nat.mul_le_mul_left _ hi
    have hh (i) : ∃ x y, IBox (A*n) (P (j i)) x ∧ IBox (A*n) W y ∧ x+y=v := by
      obtain ⟨x,y,hx,hy,he⟩ := hv' i
      exact ⟨x,y,hx.mono hle,hy.mono hle,he⟩
    obtain ⟨z,hz,hz',he⟩ := transport hL hQ hU hp' hh
    rw [←hz]
    refine (hY z hz' (hv _ (hj _ he))).mono ?_
    unfold n T
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by unfold c; omega)

lemma realOf (h : SharpCapacity b) : RealCapacity b := by
  intro A ha
  obtain ⟨C,hc,hC⟩ := h A ha
  refine ⟨C*(1+A+A),Nat.mul_pos hc (by omega),?_⟩
  intro t ht I _ _ d d₀ hd hd₀ P W
  have h0 : d₀ ≤ A*t^b*t := hd₀.trans_eq (by ring)
  obtain ⟨k,U,hk,hU⟩ := hC t ht hd h0 P W
  refine ⟨k,U,hk.trans ?_,(by norm_num : (9:ℝ)/10 ≤ 99/100).trans (hU.trans (Cube.pr_mono ?_))⟩
  · rw [mul_assoc]
    apply Nat.mul_le_mul_left
    have h1 : 1 ≤ t^(b+1) := Nat.one_le_pow _ _ (by omega)
    have h2 : d*t ≤ A*t^(b+1) := (Nat.mul_le_mul_right _ hd).trans_eq (by ring)
    rw [add_mul,add_mul,one_mul]
    omega
  · intro j hj v hv
    refine (hj v ?_).mono (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega)))
    intro i
    obtain ⟨x,y,hx,hy,he⟩ := hv i
    exact ⟨x,y,hx,hy,he.symm⟩

#print axioms sharpOf
#print axioms realOf
end Extract
end Cyclic.Orders.NearFour
end
