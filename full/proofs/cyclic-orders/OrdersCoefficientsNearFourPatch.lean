import OrdersCoefficientsNearFourUnwrap
import OrdersPromoteNearFourRecord

/-! Select a deterministic band and restrict the graph once. The
dimension bound applies to the whole subspace invisible to the band,
and to every direction on which the band is quantitatively thin. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Metric
open Finset Module Balls
open Sharp (eps)
open scoped Classical BigOperators RealInnerProductSpace
set_option autoImplicit false
variable {E G I Y α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddCommGroup G]
  [Fintype I] [Nonempty I] [Fintype α] {p : ℕ} [NeZero p] {L t j b n J : ℕ}

structure Patch (N : ℕ) (π : E →+ G) (X : I → ZMod p × G) where
  S : I → Prop
  mass : eps N ≤ Cube.pr S
  Y : Type
  θ : Y → E
  v : Subtype S → Y → ℝ
  small : ∀ i y, |v i y| ≤ 1/100
  eqn : ∀ a b c d : Subtype S, paired π X a b c d →
      ∃ z : E, ‖z‖ ≤ 16 ∧ π z = (X a).2-(X b).2-((X c).2-(X d).2) ∧
        v a-v b-(v c-v d) = linear θ z
  W : Submodule ℝ E
  dim : (finrank ℝ W)^2 ≤ N
  thin : ∀ (x : E) (R : ℝ), 0 ≤ R → (∀ i, |linear θ x i| ≤ R) →
    ∃ w ∈ W, ‖x-w‖ ≤ 2^N*R

def dimCost (b : ℕ) := 2*b+2*(b+6)^2

lemma dim_bound (hn : 2 ≤ n) (hj : J^2 ≤ b*n^3) :
    (J+6+b*n)^2 ≤ dimCost b*n^3 := by
  have h : 6+b*n ≤ (b+6)*n := by rw [add_mul]; omega
  have hl : (6+b*n)^2 ≤ (b+6)^2*n^3 :=
    (Nat.pow_le_pow_left h 2).trans (by
      rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide)))
  unfold dimCost
  rw [add_mul,mul_assoc,mul_assoc]
  nlinarith only [hj,hl,sq_nonneg ((J:ℤ)-(6+b*n))]

def scale (A b : ℕ) := A+b+2
def cost (A b c : ℕ) := dimCost b+b+scale A b*c+4*scale A b+27

lemma room {A c : ℕ} (hn : 2 ≤ n) :
    (A*n ≤ scale A b*n) ∧ (b*n ≤ scale A b*n) ∧ n ≤ scale A b*n ∧
    b*n ≤ cost A b c*n ∧ dimCost b*n ≤ cost A b c*n ∧
    scale A b*n*c + spread (scale A b*n) ≤ cost A b c*n := by
  have h : scale A b*n*c = scale A b*c*n := by ring
  have h' : 4*(scale A b*n) = 4*scale A b*n := by ring
  have ha := Nat.mul_le_mul_right n (by unfold scale; omega : A ≤ scale A b)
  have hb := Nat.mul_le_mul_right n (by unfold scale; omega : b ≤ scale A b)
  have hc := Nat.le_mul_of_pos_left n (by unfold scale; omega : 0 < scale A b)
  unfold cost spread
  simp only [add_mul]
  omega

variable [FiniteDimensional ℝ E]

theorem patch (ht : Transference) :
    ∀ A : ℕ, 1 ≤ A → ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {p : ℕ} [NeZero p] {I G E α : Type} [Fintype I] [Nonempty I]
      [AddCommGroup G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [Fintype α], finrank ℝ E ≤ 2^(A*n) →
    ∀ (π : E →+ G), Far π ((2:ℝ)^(C*n)) →
    ∀ (X : I → ZMod p × G), Function.Injective (Prod.fst ∘ X) →
    ∀ (φ : I × I → α), (metric π p).precise X φ 1 →
    Fintype.card α ≤ 2^(A*n)*Fintype.card I → Fintype.card (ZMod p) ≤ 2^(A*n)*Fintype.card I →
    Nonempty (Patch (C*n) π X) := by
  obtain ⟨c,_,hc⟩ := ht
  intro A hA
  obtain ⟨b,hb,h⟩ := records A hA
  let C := cost A b c
  refine ⟨C,by unfold C cost; omega,?_⟩
  intro n hn p _ I G E α _ _ _ _ _ _ _ hd π hπ X hi φ hφ hα hp
  obtain ⟨μ,S,R,j,l,t,J,hS,hm,hr,hμ,ht,hJ,hj,D,Y,inst,f,hD,hY,hf⟩ :=
    h n hn (metric π p) (AddMonoidHom.fst _ _) (fun h => h.1) X hi φ hφ hα hp
  rw [ZMod.card] at hμ
  let L := scale A b*n
  obtain ⟨ha,hb',hl,h₁,h₂,h₃⟩ := room (A := A) (b := b) (c := c) hn
  have hL : finrank ℝ E + 2 ≤ 2^L := by
    have hh : A*n+2 ≤ L := by unfold L scale; rw [add_mul,add_mul]; omega
    apply le_trans _ (Nat.pow_le_pow_right (by decide) hh)
    rw [pow_add]
    have hpos : 0 < (2:ℕ)^(A*n) := by positivity
    omega
  let basis := stdOrthonormalBasis ℝ E
  obtain ⟨θ,χ,hθ,hχ,hh⟩ := samples (c := c) hc basis hl hL π
    (fun z hz hnorm => hπ z hz (hnorm.trans (pow_le_pow_right₀ (by norm_num) h₃)))
  have ht' : t ≤ 2^L := ht.trans (Nat.pow_le_pow_right (by decide) hb')
  have hf' (i j') (h₁ : D i) (h₂ : D j') (he : f i = f j') :
      (walk X (j+1+l) i).1 = (walk X (j+1+l) j').1 ∧
      ∀ a b, ‖turn ((χ a-χ b) ((walk X (j+1+l) i).2-(walk X (j+1+l) j').2))-1‖ ≤ 1/1000 := by
    have hx := hf i j' h₁ h₂ he
    exact ⟨sub_eq_zero.mp hx.1,control_turn hχ hh ht' hx.2⟩
  obtain ⟨a₀,hgood⟩ := spectral_band (j := j+1) (l := l) μ X R χ D f hi hr hμ hj hD hY hf'
  let U := fun a => loud μ X (j+1) (χ a - χ a₀)
  obtain ⟨v,hv,he⟩ := unwrap_band hχ hh ht' μ S (Cube.pr_exists ((eps_pos _).trans_le hS))
    hm a₀ U (fun _ h => h)
  obtain ⟨W,hw,hthin⟩ := grid_control_centered hn basis _ (mesh_pos L) θ hθ U hgood (θ a₀)
  have hdim := Grid.small_dimension hn hw (dim_bound hn hJ)
  refine ⟨⟨S,(eps_le h₁).trans hS,Subtype U,fun a => θ a-θ a₀,v,hv,he,W,
    hdim.trans h₂,?_⟩⟩
  intro x R hR hx
  obtain ⟨w,hw,hxw⟩ := hthin x R hR (fun a ha => hx ⟨a,ha⟩)
  refine ⟨w,hw,hxw.trans ?_⟩
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right ((mesh_bound hL).trans
    (pow_le_pow_right₀ (by norm_num) ((Nat.le_add_left _ _).trans h₃))) hR

#print axioms patch
end Cyclic.Orders.NearFour.Metric
end
