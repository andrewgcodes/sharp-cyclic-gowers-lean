import OrdersTallIntegral

/-! Translate the two retained sets of tests once
and rechart the resulting common integral forms. -/
noncomputable section
namespace Cyclic.Orders.Joint.Tall
open Finset
open NearFour (Vec Lifts Freiman Separate BiAffine)
open NearFour.Exact
open Sharp (eps)
open Cube (pr)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
open NearFour.Exact.Axis
open NearFour
variable [Scale]
open NearFour.Exact.BothAxes (lifts_le rank_map rank_difference rank_coord firstCost rev rev_pr turn turn_eval stage residual plus eval_plus pass)
variable {p r s d t A C E r₁ s₁ r₂ s₂ m n : ℕ} {I : Type}


def translateTest (i₁ i : Test t d) (j : Fin d) : ℤ :=
  ((i j).val : ℤ) - (i₁ j).val

theorem translate_injective (i₁ : Test t d) : Function.Injective (translateTest i₁) := by
  intro i j h
  exact funext fun k => Fin.ext (Int.ofNat_inj.mp (sub_left_inj.mp (congrFun h k)))

theorem translate_bound (i₁ i : Test t d) (j : Fin d) :
    (translateTest i₁ i j).natAbs ≤ 2^(t^wordExp+1) := by
  have h := (i j).isLt
  have g := (i₁ j).isLt
  rw [translateTest,pow_succ (2:ℕ) (t^wordExp)]
  omega

theorem translate_eval (i₁ i : Test t d) (f : Vec d) :
    (∑ j, (translateTest i₁ i j:ℝ)*f j) = combine t d f i - combine t d f i₁ := by
  simp only [translateTest,Int.cast_sub,Int.cast_natCast,sub_mul,sum_sub_distrib,
    combine_apply,weight]

theorem count {P₁ P₂ : Finset (Test t d)}
    (h₁ : (univ : Finset (Test t d)).card ≤ 2^(C*t^entropyExp)*P₁.card)
    (h₂ : P₁.card ≤ 2^(E*t^entropyExp)*P₂.card) (i₁ : Test t d) :
    2^(t^wordExp*d) ≤ 2^(stage C E*t^entropyExp)*(P₂.image (translateTest i₁)).card := by
  rw [card_image_of_injective _ (translate_injective i₁)]
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← pow_mul] at h₁
  apply (h₁.trans (Nat.mul_le_mul_left _ h₂)).trans
  rw [← mul_assoc,← pow_add,← add_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (by unfold stage;omega)))

variable [NeZero p] {D D₁ D₂ : Domain p}
  {Z : ZMod p → Vec r} {Y : ZMod p → Vec s}
  {Z₁ : ZMod p → Vec r₁} {Y₁ : ZMod p → Vec s₁}
  {Z₂ : ZMod p → Vec r₂} {Y₂ : ZMod p → Vec s₂}
  {Q : Fin d → BiAffine r s} {f : ZMod p → ZMod p → Vec d}
  {P₁ P₂ : Finset (Test t d)} {i₀ i₁ : Test t d}
  {B U : Test t d → BiAffine r₁ s₁} {B₂ U₂ : Test t d → BiAffine s₂ r₂}

theorem ready (ht : 2 ≤ t) (h : Normal A t D Z Y Q f)
    (ho : AxisOutput C t D Z Y (forms Q) univ D₁ Z₁ Y₁ P₁ i₀ B U)
    (hp : AxisOutput E t (rev D₁) Y₁ Z₁ (fun i => turn (B i)) P₁ D₂ Y₂ Z₂ P₂ i₁ B₂ U₂) :
    Ready (stage C E) t (rev D₂) Z₂ Y₂ f := by
  refine ⟨_,count ho.count hp.count i₁,?_,?_⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact translate_bound i₁ i
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  obtain ⟨W,hw⟩ := correction ho hp ht i
  refine ⟨_,W,both ho hp i hi,fun a x hx => ?_⟩
  obtain ⟨hb,he⟩ := hw _ _ hx
  refine ⟨hb,?_⟩
  have hd : D (a,x) := ho.subset _ (hp.subset _ hx)
  have hh := whole_sub ((first h).congr a x hd i) ((first h).congr a x hd i₁)
  rw [sub_sub_sub_comm,he] at hh
  rw [translate_eval,← sub_add_eq_sub_sub]
  exact hh

#print axioms count
#print axioms ready

theorem pre_resolve_of_step (h : AxisStep) : PreResolve := by
  intro A hA
  obtain ⟨C,hC,h₁⟩ := h (firstCost A) (by unfold firstCost;omega)
  obtain ⟨E,hE,h₂⟩ := h (stage (firstCost A) C) (by unfold stage;omega)
  refine ⟨stage C E,by unfold stage;omega,fun t ht => ?_⟩
  obtain ⟨R₁,hR₁⟩ := h₁ t ht
  obtain ⟨R₂,hR₂⟩ := h₂ t ht
  refine ⟨max R₁ R₂,?_⟩
  intro p _ hp r s d D Z Y Q f hf
  obtain ⟨r₁,s₁,D₁,Z₁,Y₁,P₁,i₀,B,U,ho⟩ := hR₁ (le_trans (le_max_left _ _) hp)
    D Z Y (forms Q) (applyTests t f) univ univ_nonempty (first hf)
  obtain ⟨s₂,r₂,D₂,Y₂,Z₂,P₂,i₁,B₂,U₂,hp'⟩ := hR₂ (le_trans (le_max_right _ _) hp)
    (rev D₁) Y₁ Z₁ (fun i => turn (B i)) (residual Z₁ Y₁ U (applyTests t f) i₀)
    P₁ ⟨i₀,ho.pivot⟩ (second_tests ht hf ho)
  have hl : E*t^labelExp ≤ stage C E*t^labelExp := Nat.mul_le_mul_right _ (by unfold stage;omega)
  exact ⟨rev D₂,fun u hu => ho.subset u (hp'.subset (u.2,u.1) hu),
    by rw [rev_pr];exact (eps_le hl).trans hp'.density,
    r₂,s₂,Z₂,Y₂,lifts_le hp'.right hl,lifts_le hp'.left hl,pass ho.l_ext hp'.r_ext,
    pass ho.r_ext hp'.l_ext,ready ht hf ho hp'⟩

#check pre_resolve_of_step
#print axioms pre_resolve_of_step


theorem resolve : Resolve :=
  resolve_of_pre (pre_resolve_of_step (axis_step row_cover halving slope_expansion))

#print axioms resolve

end Cyclic.Orders.Joint.Tall
end
