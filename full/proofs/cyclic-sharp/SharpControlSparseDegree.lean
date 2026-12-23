import SharpControlSparseDefs

/-! A grading that records exactly the constant, affine and quadratic
layers needed by sparse shift interpolation. -/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord Coord.Resolution Finset
set_option autoImplicit false
variable {r d k l : ℕ} {f g : Vec r → ℝ}

structure Degree (k : ℕ) (f : Vec r → ℝ) : Prop where
  constant : k = 0 → ∀ u, f u = f 0
  affine : k ≤ 1 → ∃ c b, ∀ u, f u = c + dot b u
  quad : k ≤ 2 → Quad f

namespace Degree

lemma const (k : ℕ) (c : ℝ) : Degree (r := r) k (fun _ => c) :=
  ⟨fun _ _ => rfl,fun _ => ⟨c,0,by simp⟩,fun _ => Quad.const _⟩

lemma mono (h : k ≤ l) (hf : Degree k f) : Degree l f :=
  ⟨fun hl => hf.constant (by omega),fun hl => hf.affine (h.trans hl),
    fun hl => hf.quad (h.trans hl)⟩

lemma scale (hf : Degree k f) (t : ℝ) : Degree k (fun x => t*f x) := by
  refine ⟨fun h x => congrArg (t * ·) (hf.constant h x),?_,fun hk => (hf.quad hk).scale t⟩
  intro hk
  obtain ⟨c,b,h⟩ := hf.affine hk
  exact ⟨t*c,t • b,fun u => by simp only [h,smul_dot,mul_add]⟩

lemma add (hf : Degree k f) (hg : Degree k g) : Degree k (fun x => f x + g x) := by
  refine ⟨fun h x => congrArg₂ (· + ·) (hf.constant h x) (hg.constant h x),?_,
    fun hk => (hf.quad hk).add (hg.quad hk)⟩
  intro hk
  obtain ⟨c,b,h⟩ := hf.affine hk
  obtain ⟨a,d,h'⟩ := hg.affine hk
  exact ⟨c+a,b+d,fun u => by simp only [h,h',add_dot]; ring⟩

lemma mul (hf : Degree k f) (hg : Degree l g) : Degree (k+l) (fun x => f x * g x) := by
  by_cases hk : k = 0
  · simpa only [hk,zero_add,hf.constant hk] using hg.scale (f 0)
  by_cases hl : l = 0
  · simpa only [hl,add_zero,hg.constant hl,mul_comm (g 0)] using hf.scale (g 0)
  refine ⟨by omega,by omega,fun he => ?_⟩
  obtain ⟨c,b,h⟩ := hf.affine (by omega)
  obtain ⟨a,d,h'⟩ := hg.affine (by omega)
  have hb : Lin (fun u => dot b u) := ⟨b,fun _ => rfl⟩
  have hd : Lin (fun u => dot d u) := ⟨d,fun _ => rfl⟩
  have hh := (((Quad.const (d := r) (c*a)).add (hb.quad.scale a)).add
    (hd.quad.scale c)).add (hb.mul hd)
  convert hh using 1
  funext u
  simp only [h,h']
  ring

lemma second_zero (hf : Degree k f) (hk : k ≤ 1) : second f = 0 := by
  obtain ⟨c,b,h⟩ := hf.affine hk
  funext q
  induction q using Sym2.ind with
  | _ i j => simp only [second_apply,h,dot_add,dot_zero,Pi.zero_apply];ring

lemma first_zero (hf : Degree 0 f) : first f = 0 := by
  ext i
  exact sub_eq_zero.mpr (hf.constant rfl _)

end Degree

def grading (r : ℕ) : Grading (Vec r) where
  deg := Degree
  const := fun {k} => Degree.const k
  mono := Degree.mono
  add := Degree.add
  mul := Degree.mul

lemma linear_expansion (A : Vec r →ₗ[ℝ] Vec d) (i : Fin d) (u : Vec r) :
    A u i = dot (fun j => A (axis j 1) i) u := by
  have he : A u = ∑ j, u j • A (axis j 1) := by
    have hv : (∑ j, u j • axis j 1) = u := by
      ext j; simp [Finset.sum_apply,axis,mul_ite]
    simpa only [hv,map_smul] using (map_sum A (fun j => u j • axis j 1) Finset.univ)
  rw [he,Finset.sum_apply,dot]
  exact sum_congr rfl fun j _ => mul_comm (u j) _

lemma linear_degree (A : Vec r →ₗ[ℝ] Vec d) (i : Fin d) :
    Degree 1 (fun u => A u i) := by
  let b := fun j => A (axis j 1) i
  have hl : Lin (fun u => A u i) := ⟨b,linear_expansion A i⟩
  exact ⟨by omega,fun _ => ⟨0,b,fun u => by rw [zero_add];exact linear_expansion _ _ _⟩,
    fun _ => hl.quad⟩

#print axioms grading
#print axioms linear_degree
end Cyclic.Sharp.Transfer
