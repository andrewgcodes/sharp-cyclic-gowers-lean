import CoordResolutionGroup

/-! Quadratic functions and the loss of degree in the horizontal variable. -/
noncomputable section
namespace Cyclic.Coord.Resolution
open Finset
set_option autoImplicit false
variable {d : ℕ} {f g : Func d}

def Lin (f : Func d) : Prop := ∃ B, ∀ u, f u = dot B u
def Quad (f : Func d) : Prop := ∃ A B c, ∀ u, ev A B c u = f u

lemma Lin.zero : Lin (fun _ : Vec d => 0) := ⟨0,by simp⟩
lemma Quad.const (c : ℝ) : Quad (fun _ : Vec d => c) := ⟨0,0,c,by simp [ev]⟩

lemma Lin.add (hf : Lin f) (hg : Lin g) : Lin (fun u => f u + g u) := by
  obtain ⟨B,hB⟩ := hf
  obtain ⟨C,hC⟩ := hg
  exact ⟨B+C,by simp [add_dot,hB,hC]⟩

lemma Lin.scale (hf : Lin f) (r : ℝ) : Lin (fun u => r * f u) := by
  obtain ⟨B,hB⟩ := hf
  exact ⟨r • B,by simp [smul_dot,hB]⟩

lemma Lin.quad (hf : Lin f) : Quad f := by
  obtain ⟨B,hB⟩ := hf
  exact ⟨0,B,0,by simp [ev,hB]⟩

lemma Quad.add (hf : Quad f) (hg : Quad g) : Quad (fun u => f u + g u) := by
  obtain ⟨A,B,c,h⟩ := hf
  obtain ⟨A',B',c',h'⟩ := hg
  refine ⟨A+A',B+B',c+c', fun u => ?_⟩
  dsimp only
  rw [← h,← h']
  simp only [ev,add_dot,add_quad]
  ring

lemma Quad.scale (hf : Quad f) (r : ℝ) : Quad (fun u => r * f u) := by
  obtain ⟨A,B,c,h⟩ := hf
  refine ⟨r • A,r • B,r*c,fun u => ?_⟩
  dsimp only
  rw [← h]
  simp only [ev,smul_dot,smul_quad]
  ring

lemma Lin.mul (hf : Lin f) (hg : Lin g) : Quad (fun u => f u * g u) := by
  obtain ⟨b,hb⟩ := hf
  obtain ⟨c,hc⟩ := hg
  let A : Mat d := Sym2.lift ⟨fun i j => b i * c j + c i * b j,fun _ _ => by ring⟩
  let B : Vec d := fun i => b i * c i
  have hA (i j) : A s(i,j) = b i * c j + c i * b j := rfl
  have hdiag : diag A = (2 : ℝ) • B := by ext; simp [diag,hA,B]; ring
  have hlin (x : Vec d) : lin A x = dot c x • b + dot b x • c := by
    ext i
    simp only [lin,row,dot,hA,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_mul,add_mul,
      sum_add_distrib]
    exact congrArg₂ (· + ·) (sum_congr rfl (fun _ _ => by ring))
      (sum_congr rfl (fun _ _ => by ring))
  refine ⟨A,B,0,fun u => ?_⟩
  dsimp only
  rw [hb,hc,ev,Resolution.quad,hlin,hdiag,add_dot,smul_dot,smul_dot,smul_dot]
  ring

def first (f : Func d) : Vec d := fun i => f (axis i 1) - f 0
def second (f : Func d) : Mat d :=
  Sym2.lift ⟨fun i j => f (axis i 1 + axis j 1) - f (axis i 1) - f (axis j 1) + f 0,
    fun i j => by dsimp only; rw [add_comm (axis i 1)]; ring⟩

lemma second_apply (i j : Fin d) (f : Func d) :
    second f s(i,j) = f (axis i 1 + axis j 1) - f (axis i 1) - f (axis j 1) + f 0 := rfl

lemma Quad.eval (h : Quad f) (u : Vec d) : ev (second f) (first f) (f 0) u = f u := by
  obtain ⟨A,B,c,he⟩ := h
  have hA : second f = A := by
    funext p
    induction p using Sym2.ind with
    | _ i j => rw [second_apply,← he,← he,← he,← he,ev_second]
  have hB : first f = B := by ext i; simp only [first,← he,ev_axis,ev_zero]; ring
  rw [hA,hB,← he 0,ev_zero,he]

lemma Lin.second_add_const (h : Lin f) (r : ℝ) : second (fun x => r + f x) = 0 := by
  obtain ⟨b,hb⟩ := h
  funext p
  induction p using Sym2.ind with
  | _ i j => simp only [second_apply,hb,dot_add,dot_zero,Pi.zero_apply]; ring


variable (G : Model d)

def hor (x : Vec d) : Vec d := fun i => if G.w i = 1 then x i else 0
def vert (x : Vec d) : Vec d := fun i => if G.w i = 1 then 0 else x i
def sectionNeg (x : Vec d) : Vec d := hor G (-x)

@[simp] lemma hor_zero : hor G 0 = 0 := by ext; simp [hor]
@[simp] lemma sectionNeg_zero : sectionNeg G 0 = 0 := by simp [sectionNeg]

lemma hor_add (x y : Vec d) : hor G (x+y) = hor G x + hor G y := by
  ext i
  by_cases h : G.w i = 1 <;> simp [hor,h]
lemma hor_mul (x y : Vec d) : hor G (G.mul x y) = hor G x + hor G y := by
  ext i
  by_cases h : G.w i = 1
  · simp [hor,h,G.mul_low (G.level_one x) (G.level_one y) i (by omega)]
  simp [hor,h]

lemma hor_lin (i : Fin d) : Lin (fun u => sectionNeg G u i) := by
  by_cases h : G.w i = 1
  · exact ⟨axis i (-1),fun u => by simp [sectionNeg,hor,h]⟩
  simpa only [sectionNeg,hor,if_neg h] using! (Lin.zero (d := d))

lemma vert_level (x : Vec d) : G.level 2 (vert G x) := by
  intro i hi
  exact if_pos (by have := G.positive i; omega)

lemma factor (x : Vec d) : G.mul (hor G x) (vert G x) = x := by
  rw [G.ordered]
  · ext i
    by_cases h : G.w i = 1 <;> simp [hor,vert,h]
  · intro i j hi hj
    by_contra! h
    have ei : G.w i = 1 := by by_contra ne; exact hi (if_neg ne)
    have ej := G.sorted h.le
    exact hj (if_pos (by have := G.positive j; omega))

lemma vert_mul {x y : Vec d} (hx : G.level 2 x) (hy : G.level 2 y) :
    G.mul x y = x+y := funext fun i => G.mul_low hx hy i (Nat.lt_succ_of_le (G.degree i))

lemma vert_mul_right (x : Vec d) {y : Vec d} (hy : G.level 2 y) :
    vert G (G.mul x y) = vert G x + y := by
  have h : G.mul x y = hor G x + (vert G x + y) := by
    conv => lhs; rw [← factor G x,G.assoc,vert_mul G (vert_level G _) hy]
    apply G.ordered
    intro i j hi hj
    by_contra! e
    have ei : G.w i = 1 := by by_contra ne; exact hi (if_neg ne)
    have ej := G.sorted e.le
    exact hj (by rw [Pi.add_apply,vert_level G x j (by omega),hy j (by omega),add_zero])
  rw [h]
  ext i
  by_cases he : G.w i = 1
  · simp [vert,he,hy i (by omega)]
  simp [vert,hor,he]

def P (g : Vec d) (r : Fin d) (u : Vec d) := vert G (G.mul g (sectionNeg G u)) r

@[simp] lemma P_zero (g : Vec d) (r : Fin d) : P G g r 0 = vert G g r := by simp [P]

lemma P_mul (g h u : Vec d) (r : Fin d) :
    P G (G.mul g h) r u = P G g r (u - hor G h) + P G h r u := by
  have e : hor G (G.mul h (sectionNeg G u)) = sectionNeg G (u - hor G h) := by
    rw [hor_mul]
    ext i
    by_cases hi : G.w i = 1 <;> simp [sectionNeg,hor,hi]; ring
  unfold P
  rw [G.assoc]
  conv => lhs; rw [← factor G (G.mul h (sectionNeg G u)),e,← G.assoc,
    vert_mul_right G _ (vert_level G _)]
  rfl

lemma cross_degree {n m : ℕ} {b} (hb : Cross G.w n b) {g} (hg : G.level m g) :
    (n ≤ m → ∀ u, b g (sectionNeg G u) = 0) ∧
    (n ≤ m+1 → Lin (fun u => b g (sectionNeg G u))) ∧
    (n ≤ m+2 → Quad (fun u => b g (sectionNeg G u))) := by
  have hz {l b} (h : Cross G.w l b) (hl : l ≤ m) (u : Vec d) :
      b g (sectionNeg G u) = 0 :=
    G.cross_vanish h hg (G.level_one _) (by omega)
  induction hb with
  | zero => exact ⟨fun _ _ => rfl,fun _ => .zero,fun _ => .const 0⟩
  | pair i j =>
    have h := (hor_lin G j).scale (g i)
    exact ⟨hz (.pair i j),fun _ => h,fun _ => h.quad⟩
  | left i h ih =>
    have := G.positive i
    exact ⟨hz (.left i h),fun _ => (ih.2.1 (by omega)).scale _,fun _ => (ih.2.2 (by omega)).scale _⟩
  | right i h ih =>
    have := G.positive i
    refine ⟨hz (.right i h),fun hn => ?_,fun hn => (hor_lin G i).mul (ih.2.1 (by omega))⟩
    simp only [ih.1 (by omega),mul_zero]
    exact .zero
  | scale q h ih =>
    exact ⟨hz (.scale q h),fun hn => (ih.2.1 hn).scale _,fun hn => (ih.2.2 hn).scale _⟩
  | add h l ih il =>
    exact ⟨hz (.add h l),fun hn => (ih.2.1 hn).add (il.2.1 hn),
      fun hn => (ih.2.2 hn).add (il.2.2 hn)⟩
  | mono h _ ih => exact ⟨fun hn => ih.1 (h.trans hn),fun hn => ih.2.1 (h.trans hn),
      fun hn => ih.2.2 (h.trans hn)⟩

def err (g : Vec d) (r : Fin d) (u : Vec d) :=
  G.mul g (sectionNeg G u) r - (g r + sectionNeg G u r)

lemma P_eq (g : Vec d) (r : Fin d) (hr : G.w r ≠ 1) :
    P G g r = fun u => g r + err G g r u := by
  ext u
  simp [P,vert,err,sectionNeg,hor,hr]

lemma quad_P (g : Vec d) (r : Fin d) : Quad (P G g r) := by
  by_cases hr : G.w r = 1
  · convert Quad.const (d := d) 0 using 1
    ext; simp [P,vert,hr]
  rw [P_eq G g r hr]
  exact (Quad.const _).add ((cross_degree G (G.law r) (G.level_one g)).2.2 (G.degree r))

lemma second_level {g : Vec d} (hg : G.level 2 g) (r : Fin d) : second (P G g r) = 0 := by
  by_cases hr : G.w r = 1
  · funext p; induction p using Sym2.ind with
    | _ i j => simp [second_apply,P,vert,hr]
  rw [P_eq G g r hr]
  exact ((cross_degree G (G.law r) hg).2.1 (G.degree r)).second_add_const _

lemma first_level {g : Vec d} (hg : G.level 3 g) (r : Fin d) : first (P G g r) = 0 := by
  by_cases hr : G.w r = 1
  · ext; simp [first,P,vert,hr]
  rw [P_eq G g r hr]
  have hz (u) : err G g r u = 0 := (cross_degree G (G.law r) hg).1 (G.degree r) u
  ext; simp [first,hz]

#print axioms P_mul
#print axioms quad_P
#print axioms second_level
end Cyclic.Coord.Resolution
