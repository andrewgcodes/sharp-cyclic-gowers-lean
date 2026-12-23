import CoordResolutionForms

/-!
# Filtered embedding and the doubling map
Only the single dilation of factor two is needed. In the ordered binomial
basis its linear block is 4B − diag A. It expands every sup norm by at
least two, so no asymptotic basis conversion is needed.
-/
noncomputable section
namespace Cyclic.Coord.Resolution
set_option autoImplicit false
variable {d k : ℕ}

namespace Block

def Filtered (n : ℕ) (g : Block d) := ∀ s, wt s < n → g.get s = 0

def twice (g : Block d) : Block d where
  x := (2 : ℝ) • g.x
  a := (2 : ℝ) • g.a
  b := fun r => (4 : ℝ) • g.b r - diag (g.a r)
  c := (8 : ℝ) • g.c

lemma twice_eval (g : Block d) (r : Fin d) (v : Vec d) :
    g.twice.eval r ((2 : ℝ) • v) = 8 * g.eval r v := by
  simp only [twice,eval,ev,Pi.smul_apply,smul_eq_mul,dot_smul,sub_dot,smul_dot,
    Resolution.quad,lin_smul]
  rw [smul_lin,smul_dot,show diag ((2 : ℝ) • g.a r) = (2 : ℝ) • diag (g.a r) by rfl,smul_dot]
  ring

lemma twice_op (g h : Block d) : (g.op h).twice = g.twice.op h.twice := by
  apply ext_eval
  · simp [twice,op,smul_add]
  intro r u
  obtain ⟨v,rfl⟩ : ∃ v : Vec d, u = (2 : ℝ) • v :=
    ⟨(2⁻¹ : ℝ) • u,by rw [smul_smul,mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul]⟩
  rw [twice_eval,op_eval,op_eval,twice_eval]
  have he : (2 : ℝ) • v - h.twice.x = (2 : ℝ) • (v - h.x) := by rw [smul_sub]; rfl
  rw [he,twice_eval,mul_add]

lemma Filtered.twice {g : Block d} {n : ℕ} (hg : g.Filtered n) : g.twice.Filtered n := by
  intro s hs
  cases s with
  | X i => exact show 2 * g.x i = 0 by rw [show g.x i = 0 from hg (.X i) hs, mul_zero]
  | A r p => exact show 2 * g.a r p = 0 by rw [show g.a r p = 0 from hg (.A r p) hs,mul_zero]
  | C r => exact show 8 * g.c r = 0 by rw [show g.c r = 0 from hg (.C r) hs,mul_zero]
  | B r i =>
    have hb : g.b r i = 0 := hg (.B r i) hs
    have ha : g.a r s(i,i) = 0 := hg (.A r s(i,i)) (by simpa [wt,rank] using
      (show 1 < n from lt_trans (show 1 < 2 by decide) hs))
    change 4 * g.b r i - g.a r s(i,i) = 0
    rw [ha,hb,mul_zero,sub_zero]

lemma Integer.twice {g : Block d} (hg : g.Integer) : g.twice.Integer := by
  have int (n : ℕ) : IsZ n := ⟨n,by simp⟩
  intro s
  cases s with
  | X i => exact (show IsZ 2 by simpa using int 2).mul (hg (.X i))
  | A r p => exact (show IsZ 2 by simpa using int 2).mul (hg (.A r p))
  | B r i => exact ((show IsZ 4 by simpa using int 4).mul (hg (.B r i))).sub (hg (.A r s(i,i)))
  | C r => exact (show IsZ 8 by simpa using int 8).mul (hg (.C r))

def iter (g : Block d) : ℕ → Block d
  | 0 => g
  | n+1 => (iter g n).twice

lemma iter_op (g h : Block d) (n : ℕ) : (g.op h).iter n = (g.iter n).op (h.iter n) := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [iter,ih,twice_op]; rfl

lemma Integer.iter {g : Block d} (hg : g.Integer) (n : ℕ) : (g.iter n).Integer := by
  induction n with
  | zero => exact hg
  | succ _ ih => exact ih.twice

lemma Filtered.iter {g : Block d} {m : ℕ} (hg : g.Filtered m) (n : ℕ) : (g.iter n).Filtered m := by
  induction n with
  | zero => exact hg
  | succ _ ih => exact ih.twice

lemma Small.twice {g : Block d} {R : ℝ} (hr : 0 ≤ R) (hg : g.Small R) :
    g.twice.Small (8*R) := by
  intro s
  have h := hg s
  cases s with
  | X i | A r p | C r =>
    simp only [Block.get,Block.twice,Pi.smul_apply,smul_eq_mul,abs_mul] at h ⊢
    norm_num
    linarith
  | B r i =>
    have ha := hg (.A r s(i,i))
    change |4 * g.b r i - g.a r s(i,i)| ≤ _
    simp only [get,abs_le] at h ha ⊢
    constructor <;> linarith

lemma Small.half {g : Block d} {R : ℝ} (hr : 0 ≤ R) (hg : g.twice.Small R) :
    g.Small (R/2) := by
  intro s
  have h := hg s
  cases s with
  | X i | A r p | C r =>
    simp only [Block.get,Block.twice,Pi.smul_apply,smul_eq_mul,abs_le] at h ⊢
    constructor <;> linarith
  | B r i =>
    have ha := hg (.A r s(i,i))
    simp only [Block.get,Block.twice,Pi.smul_apply,Pi.sub_apply,diag,smul_eq_mul,abs_le] at h ha ⊢
    constructor <;> linarith
end Block

variable (G : Model d)

def embed (g : Vec d) : Block d where
  x := hor G g
  a := fun r => second (P G g r)
  b := fun r => first (P G g r)
  c := vert G g

lemma embed_eval (g : Vec d) (r : Fin d) (u : Vec d) :
    (embed G g).eval r u = P G g r u := by
  simpa only [P_zero] using! (quad_P G g r).eval u

lemma embed_mul (g h : Vec d) : embed G (G.mul g h) = (embed G g).op (embed G h) := by
  apply Block.ext_eval
  · exact hor_mul G _ _
  intro r u
  rw [Block.op_eval,embed_eval,embed_eval,embed_eval,P_mul]
  rfl

lemma embed_filtered {n : ℕ} {g} (hg : G.level n g) : (embed G g).Filtered n := by
  intro s hs
  cases s with
  | X i =>
    change hor G g i = 0
    by_cases e : G.w i = 1
    · simp [hor,e,hg i (e.trans_lt hs)]
    simp [hor,e]
  | A r p =>
    exact congrFun (second_level G (G.level_mono hs hg) r) p
  | B r i =>
    exact congrFun (first_level G (G.level_mono hs hg) r) i
  | C r =>
    have h0 := G.level_four (G.level_mono hs hg)
    simp [Block.get,embed,h0,vert]

lemma P_integral {g u : Vec d} (hg : integral g) (hu : integral u) (r : Fin d) :
    IsZ (P G g r u) := by
  have hneg : integral (sectionNeg G u) := by
    intro i
    by_cases hi : G.w i = 1
    · rw [sectionNeg,hor,if_pos hi]; exact IsZ.neg (hu i)
    exact ⟨0,by simp [sectionNeg,hor,hi]⟩
  by_cases hr : G.w r = 1
  · simp [P,vert,hr]; exact .zero
  simpa only [P,vert,if_neg hr] using! (G.mul_integral hg hneg r)

lemma embed_integral {g} (hg : integral g) : (embed G g).Integer := by
  have ha (i : Fin d) : integral (axis i 1) := by simpa using axis_int i 1
  have h (u : Vec d) (hu : integral u) := P_integral G hg hu
  intro s
  cases s with
  | X i =>
    by_cases hi : G.w i = 1
    · exact show IsZ (hor G g i) by rw [hor,if_pos hi]; exact hg i
    exact ⟨0,by simp [Block.get,embed,hor,hi]⟩
  | A r p =>
    induction p using Sym2.ind with
    | _ i j =>
      have hij : integral (axis i 1 + axis j 1) := fun z => IsZ.add (ha i z) (ha j z)
      exact (((h _ hij r).sub (h _ (ha i) r)).sub (h _ (ha j) r)).add (h _ integral_zero r)
  | B r i => exact (h _ (ha i) r).sub (h _ integral_zero r)
  | C r => simpa only [P_zero] using! h _ integral_zero r

def project (b : Block d) : Vec d := fun i => if G.w i = 1 then b.x i else b.c i

@[simp] theorem project_embed (g : Vec d) : project G (embed G g) = g := by
  ext i
  by_cases h : G.w i = 1 <;> simp [project,embed,hor,vert,h]

lemma project_integral {b : Block d} (hb : b.Integer) : integral (project G b) := by
  intro i
  by_cases h : G.w i = 1
  · rw [project,if_pos h]; exact hb (.X i)
  rw [project,if_neg h]; exact hb (.C i)

lemma project_small {b : Block d} {R : ℝ} (hR : 0 ≤ R) (hb : b.Small R) :
    ‖project G b‖ ≤ R := by
  apply (pi_norm_le_iff_of_nonneg hR).mpr
  intro i
  rw [Real.norm_eq_abs,project]
  split
  · exact hb (.X i)
  exact hb (.C i)

def theta (k : ℕ) : Model.Hom G (U d k) where
  toFun g := pack (fun t => (embed G g).iter t.val)
  mul g h := by
    apply ext_read
    intro t
    simp [embed_mul,Block.iter_op]
  level n g hg := by
    apply all_keys
    intro t s
    rw [pack_key,weight_U]
    exact ((embed_filtered G hg).iter t.val) s
  lattice g hg := by
    apply (integer_iff _).mpr
    intro t
    rw [read_pack]
    exact (embed_integral G hg).iter _

@[simp] lemma theta_read (k : ℕ) (g : Vec d) (t : Fin k) :
    read ((theta G k).toFun g) t = (embed G g).iter t.val := read_pack (fun t : Fin k => (embed G g).iter t.val) t

theorem theta_injective {x y : Vec d} :
    (U d (k+1)).EquivMod ((theta G (k+1)).toFun x) ((theta G (k+1)).toFun y) ↔
      G.EquivMod x y := by
  refine ⟨fun h => ?_, (theta G (k+1)).equiv⟩
  rw [Model.EquivMod,← (theta G (k+1)).inv,← (theta G (k+1)).mul] at h
  have he := (integer_iff _).mp h 0
  rw [theta_read] at he
  change (embed G _).Integer at he
  simpa [Model.EquivMod] using project_integral G he

#print axioms embed_mul
#print axioms theta
#print axioms theta_injective
end Cyclic.Coord.Resolution
