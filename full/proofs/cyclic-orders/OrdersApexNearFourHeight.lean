import OrdersApexNearFourSite

/-! At a single site an elementary commutator is a signed axis.
On a shared group a commutator can hit several marked axes. Its
individual coordinates are read off at one site each, without
summing them. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Pattern
open Nil (Raw Model axis)
open scoped Classical Matrix
set_option autoImplicit false
variable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Pattern ι) (m : ℕ) [NeZero m]

omit [Fintype ι] [DecidableEq ι] in
lemma select_one (t u : Fin 1) (i j : ι) (s : ℝ) :
    P.select 1 t u i j s = s := if_pos (Subsingleton.elim _ _)

lemma read_axis_one (t u : Fin 1) {i j : ι} (h : P.edge i j) (s : ℝ) :
    P.read 1 (axis (P.key 1 u i j h) s) t = 1 + Matrix.single i j s := by
  rw [P.read_axis,P.select_one]

theorem raw_comm_one (t u v : Fin 1) {a b c d : ι} (h : P.edge a b) (g : P.edge c d)
    (s r : ℝ) :
    P.read 1 ((P.raw 1).commAxis (P.key 1 u a b h) (P.key 1 v c d g) s r) t =
      1 + (Matrix.single a b s * Matrix.single c d r -
        Matrix.single c d r * Matrix.single a b s) := by
  simp only [Raw.commAxis,raw,read_join,Pi.mul_apply,read_axis_one,← Matrix.single_neg]
  apply Nil.Tri.shear_comm
  · exact Matrix.single_mul_single_of_ne _ _ _ _ (P.ne h).symm _
  · exact Matrix.single_mul_single_of_ne _ _ _ _ (P.ne g).symm _
  by_cases hbc : b=c
  · subst c
    exact .inr (Matrix.single_mul_single_of_ne _ _ _ _ (P.ne (P.trans h g)).symm _)
  exact .inl (Matrix.single_mul_single_of_ne _ _ _ _ hbc _)

theorem unit_comm_one : (P.raw 1).UnitComm := by
  unfold Raw.UnitComm
  refine P.keys 1 ?_
  intro u a b hab
  refine P.keys 1 ?_
  intro v c d hcd
  by_cases hbc : b = c
  · subst c
    refine Or.inr (Or.inl ⟨P.key 1 0 a d (P.trans hab hcd),fun s t => ?_⟩)
    apply P.read_inj 1
    funext l
    rw [P.raw_comm_one,P.read_axis_one,Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne t b d a (P.ne (P.trans hab hcd)).symm s,sub_zero]
  by_cases hda : d = a
  · subst d
    refine Or.inr (Or.inr ⟨P.key 1 0 c b (P.trans hcd hab),fun s t => ?_⟩)
    apply P.read_inj 1
    funext l
    rw [P.raw_comm_one,P.read_axis_one,Matrix.single_mul_single_of_ne s a b c hbc t,
      Matrix.single_mul_single_same,zero_sub,Matrix.single_neg,mul_comm t]
  left
  intro s t
  apply P.read_inj 1
  funext l
  rw [P.raw_comm_one,P.read_zero,Matrix.single_mul_single_of_ne s a b c hbc t,
    Matrix.single_mul_single_of_ne t c d a hda s,sub_zero,add_zero]

theorem site_comm (t : Fin m) (x y : Vec (P.dim m)) :
    P.site m t ((P.model m).comm x y) =
      (P.model 1).comm (P.site m t x) (P.site m t y) := by
  change (P.siteHom m t).toFun ((P.model m).comm x y) = _
  simp only [Model.comm,(P.siteHom m t).mul,(P.siteHom m t).inv]
  rfl

theorem comm_scalar (i j k : Fin (P.dim m)) :
    ∃ z : ℝ, (z = 0 ∨ z = 1 ∨ z = -1) ∧
      ∀ s r, (P.model m).comm (axis i s) (axis j r) k = z*s*r := by
  revert i j k
  refine P.keys m ?_
  intro u a b hab
  refine P.keys m ?_
  intro v c d hcd
  refine P.keys m ?_
  intro t l q hlq
  obtain ⟨z,hz,he⟩ := (P.raw 1).commAxis_scalar P.unit_comm_one
    (P.key 1 0 a b hab) (P.key 1 0 c d hcd) (P.key 1 0 l q hlq)
  have hh (s r : ℝ) :
      (P.model m).comm (axis (P.key m u a b hab) s) (axis (P.key m v c d hcd) r)
        (P.key m t l q hlq) =
      z * P.select m t u a b s * P.select m t v c d r := by
    rw [← P.site_key m t ((P.model m).comm _ _) 0 hlq,P.site_comm,P.site_axis,P.site_axis]
    exact he _ _
  by_cases h1 : P.home m t a b = P.home m u a b
  · by_cases h2 : P.home m t c d = P.home m v c d
    · exact ⟨z,hz,by simpa only [select,h1,h2,if_true] using hh⟩
    exact ⟨0,.inl rfl,fun s r => by rw [hh];simp [select,h2]⟩
  exact ⟨0,.inl rfl,fun s r => by rw [hh];simp [select,h1]⟩

theorem bracket_eq (i j k : Fin (P.dim m)) :
    (P.model m).bracket i j k = (P.model m).comm (axis i 1) (axis j 1) k := by
  obtain ⟨c,_,hc⟩ := P.comm_scalar m i j k
  have ht (a : ℝ) : deriv (fun t : ℝ => a*t) 0 = a := by
    simpa only [mul_one] using ((hasDerivAt_id' (0:ℝ)).const_mul a).deriv
  simp only [Model.bracket,hc,ht,mul_one]

theorem heights : (P.model m).Rationality 1 ∧ (P.model m).PresentationHeight 1 := by
  constructor
  · intro i j k
    obtain ⟨c,hc,he⟩ := P.comm_scalar m i j k
    rw [P.bracket_eq m,he,mul_one,mul_one]
    rcases hc with rfl|rfl|rfl
    · exact ⟨0,by norm_num⟩
    · exact ⟨1,by norm_num⟩
    · exact ⟨-1,by norm_num⟩
  intro i j k
  obtain ⟨c,hc,he⟩ := P.comm_scalar m i j k
  rw [he,mul_one,mul_one]
  rcases hc with rfl|rfl|rfl <;> norm_num

theorem realized : (P.model m).Realized :=
  (P.model m).realized (P.heights m).1 (P.heights m).2

#print axioms unit_comm_one
#print axioms comm_scalar
#print axioms heights
#print axioms realized
end Cyclic.Orders.NearFour.Pattern
end
