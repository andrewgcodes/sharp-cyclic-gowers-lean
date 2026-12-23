import NetworkDilationAtoms

/-! Dilation obstruction. Short intervals are handled by the dense kernel
lemma, avoiding a separate cyclic-grid classification. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Network.Dilation
open Counting
open Cube (values defects len pr)
set_option autoImplicit false

variable {H G V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [AddCommGroup V]
variable {d k r n m T p e : ℕ} {B : ℚ}

variable {A : Finset H} {χ : H →+ Tor d}

lemma small_span (W : Space d) (hb : B < 1) : shortSpan W B = ⊥ := by
  apply eq_bot_iff.mpr
  apply hull_le
  intro c hc
  have h : Bound B (rat c) := hc.1
  have he : rat c = 0 := by
    funext i
    have hi : |(c i:ℚ)| < 1 := lt_of_le_of_lt (h i) hb
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at hi
    have hh : (c i).natAbs < 1 := by exact_mod_cast hi
    have he := Int.natAbs_eq_zero.mp (by omega : (c i).natAbs = 0)
    simp [rat,he]
  rw [he]
  exact Submodule.zero_mem _

theorem interval_obstruction (hp : Nat.Prime p) (hann : ∀ x : H, p^e • x = 0)
    (ht : T < p) (ha : Fintype.card H ≤ T * A.card) (hb : 0 ≤ B) (hsmall : (6*T+3)*B < 1)
    (z : H → Q d) (hz : ∀ x, res d (z x) = χ x)
    (h : ∀ x ∈ A, ∀ y ∈ A, Bound B (z x - z y)) : χ = 0 := by
  obtain ⟨a,h₀⟩ := card_pos.mp (dense_pos ha)
  apply char_vanish hp hann ht _ ha (c := χ a)
  intro x hx
  have hl := fibre_span hb z χ ⊤ ha a
    (fun y hy => ⟨Submodule.mem_top,h _ hy _ h₀,by rw [map_sub,hz,hz,map_sub]⟩) x hx
  rw [small_span _ hsmall,Submodule.mem_bot,sub_eq_zero] at hl
  rw [← hz,← hz,hl]

omit [AddCommGroup H] in
lemma iterate_cover (m : ℕ) (z : H → Q d) (σ : H → H)
    (hc : (values (fun x => m • z x - z (σ x))).card ≤ T) (j : ℕ) :
    ∃ (f : H → Q d) (u : H → H), (values f).card ≤ T^j ∧
      ∀ x, (m^j) • z x = z (u x) + f x := by
  induction j with
  | zero =>
    refine ⟨fun _ => 0,id,?_,by simp⟩
    rw [pow_zero]
    exact (card_values _ {0} (fun _ => mem_singleton_self _)).trans (by simp)
  | succ j ih =>
    obtain ⟨f,u,hf,he⟩ := ih
    let g := fun x => m • z x - z (σ x)
    have hgu : (values (fun x => g (u x))).card ≤ T :=
      (card_values _ (values g) (fun _ => Cube.value_mem _ _)).trans hc
    refine ⟨fun x => m • f x + g (u x),σ ∘ u,?_,?_⟩
    · rw [pow_succ]
      exact (joint_values f (fun x => g (u x)) (fun y w => m • y + w)).trans (Nat.mul_le_mul hf hgu)
    · intro x
      rw [pow_succ',mul_smul,he,smul_add]
      dsimp only [Function.comp_apply,g]
      abel

lemma iterate_clustering (z : H → Q d) (σ : H → H)
    (hc : (values (fun x => m • z x - z (σ x))).card ≤ T)
    (hb : ∀ x, Bound B (z x)) (hm : 0 < m) (j : ℕ) :
    ∃ S : Finset H, Fintype.card H ≤ T^j * S.card ∧
      ∀ x ∈ S, ∀ y ∈ S, Bound ((B+B)/(m:ℚ)^j) (z x - z y) := by
  obtain ⟨f,u,hf,he⟩ := iterate_cover m z σ hc j
  obtain ⟨S,a,hs,_,ha⟩ := large_atom _ hf
  refine ⟨S,hs,?_⟩
  intro x hx y hy i
  have e : (m^j) • (z x - z y) = z (u x) - z (u y) := by
    rw [smul_sub,he,he,ha _ hx,ha _ hy,add_sub_add_right_eq_sub]
  have h := ((hb (u x)).sub (hb (u y))) i
  rw [← e,Pi.smul_apply,nsmul_eq_mul,Nat.cast_pow,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (m:ℚ)^j),mul_comm] at h
  exact (le_div_iff₀ (by positivity)).mpr h

def iterations (b : ℕ) := Nat.log 2 (18*b) + 1

lemma width_small {b : ℕ} (ht : 0 < T) (hm : 2*T ≤ m) :
    (6*((T^iterations b:ℕ):ℚ)+3)*(((b:ℚ)+b)/(m:ℚ)^iterations b) < 1 := by
  let j := iterations b
  have h₀ : 0 < m := by omega
  rw [← mul_div_assoc,div_lt_one (by positivity)]
  have h₁ : (6*(T^j)+3)*(b+b) < m^j := by
    have h₂ : 18*b < 2^j := Nat.lt_pow_succ_log_self (by decide) _
    have ht' : 1 ≤ T^j := one_le_pow₀ ht
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_left hm j)
    rw [mul_pow]
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right h₂ ht')
    nlinarith
  exact_mod_cast h₁

theorem dilation_obstruction (hp : Nat.Prime p) (hann : ∀ x : H, p^e • x = 0) {b : ℕ}
    (ht : 0 < T) (hm : 2*T ≤ m) (hlarge : T^iterations b < p)
    (z : H → Q d) (σ : H → H) (hz : ∀ x, res d (z x) = χ x)
    (hb : ∀ x, Bound b (z x))
    (hc : (values (fun x => m • z x - z (σ x))).card ≤ T) : χ = 0 := by
  obtain ⟨S,hS,h⟩ := iterate_clustering z σ hc hb (by omega) (iterations b)
  exact interval_obstruction hp hann hlarge hS (by positivity) (width_small ht hm) z hz h

#print axioms interval_obstruction
#print axioms dilation_obstruction

end Cyclic.Network.Dilation
end
