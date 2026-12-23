import SharpControlQuotDefs

/-! Interpolation on the retained passive coordinates. All polynomial and
filtration estimates use only their multiplication law. -/
noncomputable section
namespace Cyclic.Sharp.Transfer.QuotSplit
open Coord Sparse
set_option autoImplicit false
variable {d r n : ℕ} {ι κ : Type} [Fintype κ] [DecidableEq ι]
  {G : Model d} {τ : ι} {C : ι → Matrix κ κ ℚ} {t : ι → ℕ}
  (S : QuotSplit G r τ C) (M : Data C t)

def values (g : Vec d) (u : Vec r) : Point κ t ℝ :=
  M.cover (S.x g) (S.v (S.residue g u))

lemma values_mul (g h : Vec d) (u : Vec r) :
    S.values M (G.mul g h) u =
      target (S.values M g (u+S.a h)) (S.values M h u) := by
  have hv : S.v (S.residue (G.mul g h) u) = fun i =>
      S.v (S.residue g (u+S.a h)) i + S.v (S.residue h u) i +
        rationalBil (C i) (S.x g) (S.x h) := by
    rw [S.residue_mul]
    funext i
    rw [S.passive _ _ (S.active_residue _ _) (S.active_residue _ _) i,
      S.horizontal_residue,S.horizontal_residue]
  rw [values,values,values,S.horizontal_mul,hv,M.cover_mul]

lemma values_drop {g : Vec d} (hg : G.level n g) (i : ι) :
    Drop n (Shift.centerWt τ i) (fun u => (S.values M g u).v i) := by
  have ha : Drop (r := r) n (Shift.centerWt τ i)
      (fun _ => correction (M.E i) (fun j => S.x g j / (M.q:ℝ))) := by
    apply Drop.const
    intro h
    have hn : 1 < n := by unfold Shift.centerWt at h; split at h <;> omega
    rw [S.horizontal_vanish hg hn]
    simp [correction,bil]
  exact (S.central_drop hg i).add ha

lemma shape (g : Vec d) : Shift.Shape τ (S.values M g) := by
  refine ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun i => ?_,fun i h => ?_⟩
  · exact (S.values_drop M (G.level_one g) i).degree.quad (by
      unfold Shift.centerWt;split <;> decide)
  exact (S.values_drop M (G.level_one g) i).degree.second_zero
    (by simp only [Shift.centerWt,if_neg h];decide)

def element (g : Vec d) := Shift.interpolate τ (S.a g) (S.values M g)

lemma element_eval (g : Vec d) (u : Vec r) :
    Shift.eval τ (S.element M g) u = S.values M g u :=
  Shift.eval_interpolate τ _ (S.shape M g) u

lemma element_mul (g h : Vec d) :
    S.element M (G.mul g h) = Shift.op τ (S.element M g) (S.element M h) := by
  unfold element
  rw [S.active_mul]
  exact Shift.interpolate_op τ _ _ (S.shape M _) (S.shape M _) (S.shape M _)
    (S.values_mul M g h)

lemma element_level {g : Vec d} (hg : G.level n g) :
    Shift.AtLevel τ (S.element M g) n := by
  refine ⟨S.active_vanish hg,fun hn => ?_,fun hn => ?_,fun hn => ?_,fun hn => ?_,
    fun i hi => ?_,fun i hi => ?_⟩
  · ext i
    simp [element,Shift.interpolate,values,Data.cover,Data.embed,S.horizontal_vanish hg hn]
  · funext i j
    simp [element,Shift.interpolate,values,Data.cover,Data.embed,Data.s,lin,S.horizontal_vanish hg hn]
  · funext i j
    simp [element,Shift.interpolate,values,Data.cover,Data.embed,Data.tcoord,lin,S.horizontal_vanish hg hn]
  · exact (S.values_drop M hg τ).degree.second_zero (by simp [Shift.centerWt];omega)
  · exact (S.values_drop M hg i).vanish hi 0
  have h := (S.values_drop M hg i).degree
  rw [Nat.sub_eq_zero_of_le (by omega : Shift.centerWt τ i ≤ n)] at h
  exact h.first_zero

variable [Fintype ι]

def embed (g : Vec d) := Shift.pack τ (S.element M g)

lemma embed_filtered : Filtered G (Shift.model κ t r τ) (S.embed M) := by
  constructor
  · intro g h
    rw [embed,embed,embed,Shift.pack_mul,S.element_mul]
  exact fun n g hg => (Shift.level_iff τ _ n).mpr (S.element_level M hg)

omit [Fintype ι] in
lemma rational_sec {u : Vec r} (hu : RatVec u) : RatVec (S.sec u) := by
  intro i
  rw [linear_expansion]
  apply IsQ.sum
  intro j
  have hj := rat_int (S.sec_int (axis j 1) (by simpa using axis_int j 1))
  exact IsQ.mul (hj i) (hu j)

omit [Fintype ι] in
lemma rational_residue {g : Vec d} (hg : RatVec g) {u : Vec r} (hu : RatVec u) :
    RatVec (S.residue g u) := by
  have ha : RatVec (u + S.a g) := fun i => IsQ.add (hu i) ((S.a_deg i).rational hg)
  exact rat_mul G (rat_inv G (S.rational_sec ha)) (rat_mul G hg (S.rational_sec hu))



theorem embed_rational {g : Vec d} (hg : RatVec g) : RatVec (S.embed M g) := by
  have hx (j : κ) : IsQ (S.x g j / M.q) := IsQ.div ((S.x_deg j).rational hg) (IsQ.nat _)
  refine Shift.rational_interpolate τ (a := S.a g) (P := S.values M g)
    (fun i => (S.a_deg i).rational hg) hx (fun i h => ?_) (fun i h => ?_) (fun i u hu => ?_)
  · exact IsQ.linear (M.b i h) hx
  · exact IsQ.linear (M.a i h) hx
  exact IsQ.add ((S.v_deg i).rational (S.rational_residue hg (rat_int hu)))
    (IsQ.correction_rat (M.E i) hx)

theorem embed_continuous : Continuous (S.embed M) := by
  have hx (j : κ) : Continuous (fun g => S.x g j / M.q) :=
    ((S.x_deg j).continuous).div_const _
  have hv (i : ι) (u : Vec r) : Continuous (fun g => S.v (S.residue g u) i) :=
    (S.v_deg i).continuous.comp (S.continuous_residue u)
  refine Shift.continuous_interpolate τ (a := S.a) (P := S.values M)
    S.continuous_a hx (fun i h => ?_) (fun i h => ?_) (fun i u => ?_)
  · exact continuous_finsetSum _ (fun j _ => continuous_const.mul (hx j))
  · exact continuous_finsetSum _ (fun j _ => continuous_const.mul (hx j))
  apply (hv i u).add
  change Continuous (fun g => correction (M.E i) (fun j => S.x g j / M.q))
  unfold correction bil
  exact ((continuous_finsetSum _ (fun j _ => continuous_finsetSum _
      (fun k _ => (continuous_const.mul (hx j)).mul (hx k)))).sub
    (continuous_finsetSum _ (fun j _ => continuous_const.mul (hx j)))).div_const _

#print axioms element_mul
#print axioms embed_filtered
#print axioms embed_rational
#print axioms embed_continuous
end Cyclic.Sharp.Transfer.QuotSplit
