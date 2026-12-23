import NetworkDilationRows

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Network.Dilation
open Counting
open Cube (values defects len pr)
set_option autoImplicit false

variable {H G V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [AddCommGroup V]
variable {d k r n m T p e : ℕ} {B : ℚ}

variable {c : ℕ}
open Cube (delta plane)

def finalRank (n c : ℕ) := liftRank (n*3) + rank n c
def finalRange (n c : ℕ) := liftTags (n*3) * globalRange n c
def limit (c n : ℕ) := max (rowLimit n c) (2^((n*3)^50))

omit [Fintype H] in
lemma hom_delta (χ : H →+ G) (b : Cube.Box H) : delta χ b = 0 := by
  rcases b with ⟨x,a,b,c⟩
  rw [Cube.delta_planes]
  simp only [plane,map_add]
  abel

omit [Fintype H] in
lemma bil_plane (γ : Bil H d) (x b c : H) :
    plane (fun y => γ y y) x b c = γ b c + γ c b := by
  simp only [plane,map_add,AddMonoidHom.add_apply]
  abel

omit [Fintype H] in
lemma bil_delta (γ : Bil H d) (b : Cube.Box H) : delta (fun y => γ y y) b = 0 := by
  rcases b with ⟨x,a,b,c⟩
  rw [Cube.delta_planes,bil_plane,bil_plane,sub_self]

omit [Fintype H] in
lemma integral_delta (z : H → Q d) (β : H → Tor d) (hz : ∀ x, res d (z x) = β x)
    {b : Cube.Box H} (hb : delta β b = 0) : Integral (delta z b) := by
  unfold Integral delta Cube.alt
  simp only [map_sub,hz]
  exact hb

def stack (z : H → Q d) (γ : Bil H k) : H → Q (d+k) :=
  fun x => Fin.append (z x) (rep (γ x x))

omit [Fintype H] in
lemma stack_delta (z : H → Q d) (χ : H →+ Tor d) (hz : ∀ x, res d (z x) = χ x)
    (γ : Bil H k) (b : Cube.Box H) (i : Fin (d+k)) :
    ∃ a : ℤ, delta (stack z γ) b i = (a:ℚ) := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    obtain ⟨a,ha⟩ := integral_iff.mp (integral_delta z χ hz (hom_delta χ b)) j
    exact ⟨a,by simpa only [delta,Cube.alt,Pi.sub_apply,stack,Fin.append_left] using ha⟩
  · intro j
    obtain ⟨a,ha⟩ := integral_iff.mp
      (integral_delta (fun x => rep (γ x x)) (fun x => γ x x) (fun _ => res_rep _) (bil_delta γ b)) j
    exact ⟨a,by simpa only [delta,Cube.alt,Pi.sub_apply,stack,Fin.append_right] using ha⟩

omit [Fintype H] in
lemma stack_bound (z : H → Q d) (γ : Bil H k) (hz : ∀ x, Bound m (z x)) (hm : 1 ≤ m) :
    ∀ x, Bound m (stack z γ x) := by
  intro x i
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [stack,Fin.append_left]
    exact hz x j
  · intro j
    rw [stack,Fin.append_right]
    exact (rep_bound _ _).trans (Nat.one_le_cast.mpr hm)

variable [Module ℚ V]

def joined (A : Read d V) (P : Read k V) : Read (d+k) V :=
  (2:ℚ)⁻¹ • ((A.comp (LinearMap.funLeft ℚ ℚ (Fin.castAdd k))) +
    (P.comp (LinearMap.funLeft ℚ ℚ (Fin.natAdd d))))

omit [Fintype H] in
lemma join_eq (q t : H → V) (A : Read d V) (P : Read k V) (z : H → Q d) (γ : Bil H k)
    (h : ∀ x, diagonal q x = A (z x) + t x) (x : H) :
    q x = joined A P (stack z γ x) + (2:ℚ)⁻¹ • (t x + Err (row q) P γ x x) := by
  have h₁ : LinearMap.funLeft ℚ ℚ (Fin.castAdd k) (stack z γ x) = z x := by
    funext j
    exact Fin.append_left _ _ _
  have h₂ : LinearMap.funLeft ℚ ℚ (Fin.natAdd d) (stack z γ x) = rep (γ x x) := by
    funext j
    exact Fin.append_right _ _ _
  rw [joined,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    h₁,h₂,← smul_add,Err]
  have he := h x
  unfold diagonal at he
  rw [show A (z x) + P (rep (γ x x)) + (t x + (row q x x - P (rep (γ x x)))) =
    (2:ℚ) • q x by
      rw [show (2:ℚ) = ((2:ℕ):ℚ) by norm_num,Nat.cast_smul_eq_nsmul,
        show (2:ℕ) • q x = A (z x)+t x+row q x x from sub_eq_iff_eq_add.mp he]
      abel,inv_smul_smul₀ (by norm_num : (2:ℚ) ≠ 0)]

theorem finish (hex : ExactDilation c) (hn : 2 ≤ n) (hp : Nat.Prime p)
    (hann : ∀ x : H, p^e • x = 0) (hlarge : limit c n < p)
    (q : H → V) (hq : cnt (delta q) ≤ 2^n) :
    ∃ (z : H → Q (finalRank n c)) (A : Read (finalRank n c) V) (t : H → V),
      (∀ x, Bound (liftSize (n*3)) (z x)) ∧
      (∀ b i, ∃ a : ℤ, delta z b i = (a:ℚ)) ∧
      cnt t ≤ finalRange n c ∧ ∀ x, q x = A (z x) + t x := by
  rw [limit,max_lt_iff] at hlarge
  obtain ⟨P,γ,hr⟩ := uniform_rows hex hn hp hann hlarge.1 q hq
  have hd := diagonal_count q hq
  rw [← pow_mul] at hd
  obtain ⟨z,A,χ,t,hz,hχ,ht,he⟩ := row_lift (by omega) hp hlarge.2 hann (diagonal q) hd
  refine ⟨stack z γ,joined A P,fun x => (2:ℚ)⁻¹ • (t x + Err (row q) P γ x x),
    stack_bound z γ hz (one_le_pow₀ (by decide)),stack_delta z χ hχ γ,?_,join_eq q t A P z γ he⟩
  have hr' := (cnt_pre (fun x : H => (x,x))
    (fun a : H×H => Err (row q) P γ a.1 a.2)).trans hr
  exact cnt_map (fun x => (2:ℚ)⁻¹ • x) (cnt_add ht hr')

#print axioms finish

end Cyclic.Network.Dilation
end
