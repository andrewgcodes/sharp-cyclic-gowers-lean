import SharpControlSparseCocycle

/-!
# The sparse shift homomorphism and its filtration

Only the top coordinate receives a quadratic slot. The horizontal
correction of the passive embedding is constant as the active variable
moves, and vanishes identically beyond the first level.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer.Split
open Coord Sparse
set_option autoImplicit false
variable {d r n : ℕ} {ι κ : Type} [Fintype κ] [DecidableEq ι]
  {G : Model d} {τ : ι} {C : ι → Matrix κ κ ℚ} {t : ι → ℕ}
  (S : Split G r τ C) (M : Data C t)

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

lemma element_detect {g : Vec d} (h : Shift.Integral (S.element M g)) : integral g := by
  have ha : integral (S.a g) := h.1
  have hp : Lattice (S.values M g 0) := h.2.1
  obtain ⟨hx,hv⟩ := (M.cover_lattice _ _).mp hp
  have he : integral (S.residue g 0) := by
    apply S.detect _ (S.active_residue g 0) _ hv
    intro i
    rw [S.horizontal_residue]
    obtain ⟨a,ha⟩ := hx i
    exact ⟨(M.q:ℤ)*a,by rw [Int.cast_mul,Int.cast_natCast,ha]⟩
  exact (S.recover g) ▸ G.mul_integral (S.sec_int _ ha) he

variable [Fintype ι]

def embed (g : Vec d) := Shift.pack τ (S.element M g)

lemma embed_filtered : Filtered G (Shift.model κ t r τ) (S.embed M) := by
  constructor
  · intro g h
    rw [embed,embed,embed,Shift.pack_mul,S.element_mul]
  exact fun n g hg => (Shift.level_iff τ _ n).mpr (S.element_level M hg)

lemma embed_detect (g : Vec d) (h : integral (S.embed M g)) : integral g :=
  S.element_detect M ((Shift.integral_pack τ _).mp h)

#print axioms values_drop
#print axioms shape
#print axioms element_mul
#print axioms embed_filtered
#print axioms embed_detect
end Cyclic.Sharp.Transfer.Split
