import OrdersCoupledSample

/-! For each tuple and each center in its first
box choose one point of the intersection where it exists.
The diameter of that part costs twice the error radius. -/
noncomputable section
namespace Cyclic.Orders.Joint.Coupled
open Finset Function
open NearFour.Exact
open NearFour.Anchor (read read_apply input Z realZ realZ_bound)
open NearFour.Metric (Close)
open NearFour (Vec)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] {S : Set G} {m r K p : ℕ}
variable {π : Vec r →+ G} {u : Fin m → G} {H : ℝ}
open Smoothed (patch Covers near)
open NearFour.Extract (eventually_small)
open Denom.Exact (IBox ev)
variable {k R t n D A B C b d e : ℕ}

section
open NearFour.Anchor (box mem_box)
variable {I : Type} [Fintype I]

theorem representatives (π : Vec r →+ G) (P : I → Fin d → G) (W : Fin e → G) (b N : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (X : α → G), ∀ a : Fin (b+1) → I, ∀ x,
      (∀ j, near π (P (a j)) W N N x) →
      ∃ i, (∀ j, near π (P (a j)) W N N (X i)) ∧ Close π (N+(N:ℝ)) (x-X i) := by
  let α := (Fin (b+1) → I) × ↥(box d N) × ↥(box e N)
  let center (i : α) := ev (P (i.1 0)) i.2.1.val + ev W i.2.2.val
  let good (i : α) (x : G) :=
    (∀ j, near π (P (i.1 j)) W N N x) ∧ Close π N (x-center i)
  have choice (i : α) : ∃ x, (∃ y, good i y) → good i x := by
    by_cases h : ∃ y, good i y
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨0,fun hy => (h hy).elim⟩
  choose X hX using choice
  refine ⟨α,inferInstance,X,?_⟩
  intro a x hx
  obtain ⟨_,⟨_,_,⟨z,hz,rfl⟩,⟨w,hw,rfl⟩,rfl⟩,he⟩ := hx 0
  let i : α := (a,⟨z,mem_box.mpr hz⟩,⟨w,mem_box.mpr hw⟩)
  obtain ⟨hy,hc⟩ := hX i ⟨x,hx,he⟩
  refine ⟨i,hy,?_⟩
  change Close π N (x-center i) at he
  simpa only [sub_sub_sub_cancel_right] using Rectify.sub he hc

lemma enlarge {x y : G} (hD : D ≤ 2^n) (hn : 1 ≤ n)
    (hy : ScaledPair.NearBox π (2^(C*n)) u (C*n) (D • y))
    (hxy : Close π (2^(A*n)+2^(A*n)) (x-y)) :
    ScaledPair.NearBox π (2^((C+A+3)*n)) u ((C+A+3)*n) (D • x) := by
  obtain ⟨z,⟨w,hw,he⟩,hc⟩ := hy
  refine ⟨z,⟨w,fun i => (hw i).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (by omega))),he⟩,?_⟩
  have hh := (hxy.nsmul D).add hc
  rw [smul_sub,sub_add_sub_cancel] at hh
  apply hh.mono
  have hd : (D:ℝ) ≤ 2^n := by exact_mod_cast hD
  have ha : (2:ℝ)^n*2^(A*n) ≤ 2^((C+A+1)*n) := by
    rw [← pow_add,add_mul,add_mul,one_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hb : (2:ℝ)^(C*n) ≤ 2^((C+A+1)*n) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  have hs : (2:ℝ)^((C+A+1)*n)*2^2 ≤ 2^((C+A+3)*n) := by
    rw [← pow_add,add_mul (C+A) 1,add_mul (C+A) 3]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [mul_add]
  linarith only [ha,hb,hs,mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (2:ℝ)^(A*n)),
    show 0 ≤ (2:ℝ)^((C+A+1)*n) by positivity]

#print axioms representatives
#print axioms enlarge
end

/-! One fixed list and one fixed positive integer
simultaneously control the whole intersection on almost all
label tuples. The real error map can have arbitrary kernel.
Neither the labels nor the test value have to be chosen in advance
of the common list. -/
section
def Intersection (b : ℕ) : Prop :=
  ∀ A : ℕ, ∃ C N : ℕ, 1 ≤ C ∧ ∀ {n t : ℕ}, N ≤ n → 2 ≤ t → t ≤ n → n ≤ t^b →
    ∀ {G I : Type} [AddCommGroup G] [Fintype I] [Nonempty I] {r d e : ℕ},
      r ≤ 2^(A*n) → d ≤ A*n^3 → e ≤ A*n^4 →
    ∀ (π : Vec r →+ G) (P : I → Fin d → G) (W : Fin e → G),
    ∃ m ≤ C*(1+e+d*t), ∃ (u : Fin m → G) (D : ℕ), 1 ≤ D ∧ D ≤ 2^n ∧
      99/100 ≤ Cube.pr (fun a : Fin (1+8*b) → I => ∀ x,
        (∀ j, ∃ y z, IBox (A*n) (P (a j)) y ∧ IBox (A*n) W z ∧
          Close π (2^(A*n)) (x-(y+z))) →
        ScaledPair.NearBox π (2^(C*n)) u (C*n) (D • x))

theorem intersection (b : ℕ) (hb : 1 ≤ b) : Intersection b := by
  intro A
  obtain ⟨C,N,hC,h⟩ := sample b A hb
  refine ⟨C+A+3,N,by omega,?_⟩
  intro n t hn ht htn hnt G I _ _ _ r d e hr hd he π P W
  obtain ⟨α,hα,X,hX⟩ := representatives π P W (8*b) (2^(A*n))
  obtain ⟨m,hm,u,D,hD,hD',hgood⟩ := h hn ht htn hnt hr hd he π P W X
  refine ⟨m,hm.trans (Nat.mul_le_mul_right _ (by omega)),u,D,hD,hD',?_⟩
  let success (q : ℕ) := 99/100 ≤ Cube.pr (fun a : Fin q → I => ∀ x,
    (∀ j, ∃ y z, IBox (A*n) (P (a j)) y ∧ IBox (A*n) W z ∧
      Close π (2^(A*n)) (x-(y+z))) →
    ScaledPair.NearBox π (2^((C+A+3)*n)) u ((C+A+3)*n) (D • x))
  change success (1+8*b)
  rw [Nat.add_comm 1 (8*b)]
  refine hgood.trans (Cube.pr_mono ?_)
  intro a ha x hx
  have hn' (i) : near π (P (a i)) W (2^(A*n)) (2^(A*n)) x := by
    obtain ⟨y,z,hy,hz,hc⟩ := hx i
    exact ⟨_,⟨y,z,hy,hz,rfl⟩,by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hc⟩
  obtain ⟨i,hi,hxy⟩ := hX a x hn'
  apply enlarge (A:=A) hD' (by omega) (ha i hi)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hxy

#print axioms intersection
end

end Cyclic.Orders.Joint.Coupled
end
