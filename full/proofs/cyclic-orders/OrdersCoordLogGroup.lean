import OrdersCoordLogWord

/-! The real group in logarithmic coordinates, with the exact logarithm
of the original lattice. A single denominator works for the entire
lattice because the logarithm is a fixed rational combination of powers. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Finset
open scoped ContDiff
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

@[simp] lemma exp_logMul (x y : Vec d) : G.exp (G.logMul x y) = G.mul (G.exp x) (G.exp y) :=
  G.exp_log _

lemma log_mul (x y : Vec d) : G.log (G.mul x y) = G.logMul (G.log x) (G.log y) := by
  simp [logMul]

lemma log_level (x : Vec d) (n : ℕ) : G.level n (G.log x) ↔ G.level n x := by
  simpa only [G.exp_log] using (G.exp_level (G.log x) n).symm

lemma logMul_assoc (x y z : Vec d) :
    G.logMul (G.logMul x y) z = G.logMul x (G.logMul y z) := by
  simp only [logMul,exp_log,G.assoc]

lemma logMul_line (x : Vec d) (t u : ℝ) :
    G.logMul (t • x) (u • x) = (t+u) • x := by
  rw [logMul,← exp_line,log_exp]

@[simp] lemma logMul_neg (x : Vec d) : G.logMul x (-x) = 0 := by
  rw [logMul,exp_neg,mul_inv,log_zero]

@[simp] lemma neg_logMul (x : Vec d) : G.logMul (-x) x = 0 := by
  rw [logMul,exp_neg,inv_mul,log_zero]

def logGroup : LogGroup d where
  step := G.step
  w := G.w
  positive := G.positive
  degree := G.degree
  sorted := G.sorted
  mul := G.logMul
  assoc := G.logMul_assoc
  line := G.logMul_line
  law := G.logMul_law

def logLattice : Set (Vec d) := {x | integral (G.exp x)}

@[simp] lemma mem_logLattice (x : Vec d) : x ∈ G.logLattice ↔ integral (G.exp x) := Iff.rfl

@[simp] lemma log_mem_logLattice (x : Vec d) : G.log x ∈ G.logLattice ↔ integral x := by
  rw [mem_logLattice,exp_log]

theorem logWeight_denom : ∃ q : ℕ, 0 < q ∧ ∀ n ∈ range (G.step+2),
    ∃ z : ℤ, (q:ℝ) * G.logWeight n = z := by
  choose r hr using G.logWeight_rat
  let q := ∏ n ∈ range (G.step+2), (r n).den
  refine ⟨q,prod_pos (fun n _ => (r n).den_pos),fun n hn => ?_⟩
  obtain ⟨m,hm⟩ := dvd_prod_of_mem (s := range (G.step+2)) (fun n => (r n).den) hn
  have he : ((r n).den:ℝ) * (r n:ℝ) = (r n).num := by
    exact_mod_cast (r n).den_mul_eq_num
  refine ⟨(m:ℤ)*(r n).num,?_⟩
  rw [hr,show q = (r n).den*m from hm,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,← he]
  ring

theorem log_denom : ∃ q : ℕ, 0 < q ∧ ∀ x, integral x → integral ((q:ℝ) • G.log x) := by
  obtain ⟨q,hq,h⟩ := G.logWeight_denom
  refine ⟨q,hq,fun x hx i => ?_⟩
  simp only [log,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,mul_sum]
  choose! r hr using h
  choose z hz using fun n => G.pow_integral hx n i
  refine ⟨∑ n ∈ range (G.step+2), r n * z n,?_⟩
  rw [Int.cast_sum]
  refine sum_congr rfl (fun n hn => ?_)
  rw [← _root_.mul_assoc,hr n hn,hz,Int.cast_mul]

theorem logLat : Lat G.logGroup G.logLattice where
  mul := by
    intro x y hx hy
    change integral (G.exp (G.logMul x y))
    rw [G.exp_logMul]
    exact G.mul_integral hx hy
  neg := by
    intro x hx
    rw [mem_logLattice,G.exp_neg]
    exact G.inv_integral hx
  zero := by simp
  denom := by
    obtain ⟨q,hq,h⟩ := G.log_denom
    refine ⟨q,hq,fun x hx => ?_⟩
    simpa only [G.log_exp] using h (G.exp x) hx
  axes := by
    intro i
    refine ⟨1,by decide,?_⟩
    rw [mem_logLattice,exp_axis]
    simpa using axis_int i 1

lemma logMul_smooth : ContDiff ℝ ∞ (fun p : Vec d × Vec d => G.logMul p.1 p.2) :=
  G.smooth_log.comp (G.smooth_M.comp
    ((G.smooth_exp.comp contDiff_fst).prodMk (G.smooth_exp.comp contDiff_snd)))

#print axioms logGroup
#print axioms log_denom
#print axioms logLat
#print axioms logMul_smooth
end Cyclic.Orders.Nil.Model
