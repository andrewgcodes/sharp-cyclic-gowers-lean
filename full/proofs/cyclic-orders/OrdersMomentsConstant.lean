import OrdersMomentsPatterns

/-! Tag-free base case: removing the span of the discrepancy rows does not
change their real readout except for a fixed positive integer factor. -/
noncomputable section
namespace Cyclic.Orders.Moments
open Finset Cube
open scoped Classical BigOperators
set_option autoImplicit false

variable {k d B : ℕ} {H A A' : Type} [AddCommGroup H] [AddCommGroup A] [AddCommGroup A']

lemma diff_map (s : Word k) (L : A →+ A') (f : H → A) (c : Params k H) :
    diff s (L ∘ f) c = L (diff s f c) := by
  simp only [diff,signed,Function.comp_apply,map_sum,map_zsmul]

def castHom (d : ℕ) : Row d →+ (Fin d → ℝ) where
  toFun := castRow
  map_zero' := by ext; simp [castRow]
  map_add' := by intros; ext; simp [castRow]

def constArray (r : Params k H → Row d) (c : Params k H) (_ : Multi k) := r c

def coherent (f : H → ℝ) (T : Row d →+ ℝ) (r : Params k H → Row d) (c : Params k H) :=
  diff univ f c = T (r c)

def coherentSplit (f : H → ℝ) (T : Row d →+ ℝ) (r : Params k H → Row d)
    (i : Fin k) (c : Params k H) (t : H) := valid (coherent f T r) i (c,t)

lemma degree_zero {α : Multi k} (h : degree α ≤ 0) : α = 0 := by
  funext i
  exact Nat.eq_zero_of_le_zero ((degree_at α i).trans h)

lemma const_discrepancy (i : Fin k) (p l r : Row d) :
    discrepancy 0 i (fun _ => p) (fun _ => l) (fun _ => r) 0 0 = p - (l+r) := by
  simp [discrepancy]

lemma constant_killed (f : H → ℝ) (T : Row d →+ ℝ) (r : Params k H → Row d)
    (w : Row d) (hw : w ∈ Rows 0 (constArray r) (coherentSplit f T r)) : T w = 0 := by
  obtain ⟨i,c,b,hg,α,hα,t,ht,rfl⟩ := hw
  have ha := degree_zero hα
  subst α
  have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
  subst t
  change T (discrepancy 0 i (fun _ => r (grow i c b)) (fun _ => r c)
    (fun _ => r (tail i c b)) 0 0) = 0
  have h := diff_split univ f i c b
  rw [Split,if_pos (mem_univ _)] at h
  have hp : diff univ f (grow i c b) = T (r (grow i c b)) := hg.1
  have hl : diff univ f c = T (r c) := hg.2.1
  have hr : diff univ f (tail i c b) = T (r (tail i c b)) := hg.2.2
  rw [const_discrepancy,map_sub,map_add,← hp,← hl,← hr,h,sub_self]

lemma constant_preserved (f : H → ℝ) (T : Row d →+ ℝ) (r : Params k H → Row d)
    (D : Removal 0 B (Rows 0 (constArray r) (coherentSplit f T r))) (x : Row d) :
    T (D.L x) = (D.D : ℝ) * T x := by
  have h := congrArg T (D.split x)
  have hz (i : Fin D.rank) := constant_killed f T r _ (D.basis i).2
  simp only [map_zsmul,map_add,map_sum,hz,smul_zero,sum_const_zero,add_zero] at h
  rw [zsmul_eq_mul,Int.cast_natCast] at h
  exact h.symm

variable [Fintype H]

lemma constant_approx {f : H → ℝ} {T : Row d →+ ℝ} {r : Params k H → Row d}
    (D : Removal 0 B (Rows 0 (constArray r) (coherentSplit f T r)))
    {η : ℝ} (h : pr (fun c => ¬coherent f T r c) ≤ η) :
    Approx univ (D.L ∘ r) (3*η) := by
  have hv (i : Fin k) :
      pr (fun z : Params k H × H => ¬coherentSplit f T r i z.1 z.2) ≤ 3*η := by
    have ht := (pr_tail i (fun c => ¬coherent f T r c)).le.trans h
    have hc := (pr_pad (fun c => ¬coherent f T r c) H).le.trans h
    have hg := (pr_grow i (fun c => ¬coherent f T r c)).le.trans h
    have h₁ := (union_bound _ _).trans (add_le_add hc ht)
    rw [show 3*η = η + (η+η) by ring]
    refine combine hg h₁ ?_
    intro z hx hy hz
    exact hz ⟨not_not.mp hx,not_not.mp (not_or.mp hy).1,not_not.mp (not_or.mp hy).2⟩
  intro i
  refine (pr_mono ?_).trans (D.formal hv i)
  intro z hz hs
  apply hz
  have hh := hs 0 (by simp [degree]) 0 (Nat.zero_le _)
  simpa [Split,constArray] using hh

lemma real_scalar_constant {s : Word k} {f : H → ℝ} {η : ℝ}
    (h : pr (fun c => diff s f c ≠ 0) ≤ η)
    (hsmall : k * η ≤ 1/4) (hun : volume k * (k*η) < 1) :
    ∃ a, pr (fun x => f x ≠ a) ≤ 2*η := by
  obtain ⟨g,hg,he⟩ := correct h hsmall hun
  let L : ℝ →+ (Unit → ℝ) := ⟨⟨fun x _ => x,rfl⟩,by intros; rfl⟩
  have h₁ (c) : diff s (L ∘ g) c = 0 := by rw [diff_map,hg,map_zero]
  have h₂ (x) : g x = g 0 := congrFun (rigid h₁ x 0) ()
  exact ⟨g 0,(pr_mono (fun x hx e => hx (e.trans (h₂ x)))).trans he⟩

#print axioms constant_approx
#print axioms real_scalar_constant
end Cyclic.Orders.Moments
end
