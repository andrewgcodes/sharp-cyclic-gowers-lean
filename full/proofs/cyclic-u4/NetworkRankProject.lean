import NetworkRankLift

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Network
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {n d k : ℕ}

namespace RankBound
open Short (SmallVec)
variable [Module ℚ V]
variable {m r : ℕ}

open Matrix
variable {A : Finset V} {U : H → Fin d → V} {R : Rel H d}

lemma projection_bound (hn : 2 ≤ n) (hk : k ≤ n) :
    k * (Short.bound k (2^n)*2^n) ≤ 2^(n^7) := by
  have h := Short.bound_le hn hk (le_refl (2^n))
  apply (Nat.mul_le_mul (hk.trans Nat.lt_two_pow_self.le) (Nat.mul_le_mul_right _ h)).trans
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide)
    (plus_bound hn (Nat.le_self_pow (by decide : 6 ≠ 0) n)
      (plus_bound hn le_rfl (Nat.le_self_pow (by decide : 5 ≠ 0) n)))

/-- Project away exactly the rational span of all small integer relations.
This makes every bounded rational relation an exact identity after projection. -/
lemma relation_projection (hn : 2 ≤ n) (hk : k ≤ n) (F : Map k V) :
    ∃ (Q₀ : Map k (Q k)) (F' : Map k V), F = F'.comp Q₀ ∧
      ∀ x, SmallVec (2^n) x →
        SmallVec (2^(n^7)) (Q₀ x) ∧ (F x = 0 → Q₀ x = 0) := by
  let S := {c : Vec k | Small (2^n) c ∧ F (rat c) = 0}
  obtain ⟨p⟩ := Short.exists_pivot (fun c : S => c.val) (fun c => c.property.1)
  obtain ⟨F',hF⟩ := p.factor F (fun c => c.property.2)
  let Q₀ := (p.proj.map (fun a => (a:ℚ))).mulVecLin
  refine ⟨Q₀,F',hF,?_⟩
  rintro x ⟨q,c,hq,hq',hc,he⟩
  have h₁ := congrArg Q₀ he
  rw [map_smul] at h₁
  have h₂ : Q₀ (Short.rat c) = Short.rat (p.proj *ᵥ c) := by
    funext i
    simp [Q₀,Matrix.mulVec_apply,dotProduct,Short.rat]
  constructor
  · have hm : 2^n ≤ 2^(n^7) := Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) n)
    exact ⟨q,p.proj *ᵥ c,hq,hq'.trans hm,fun i =>
      (p.proj_vec_le c hc i).trans (projection_bound hn hk),h₁.trans h₂⟩
  · intro hx
    have hs : c ∈ S := by
      refine ⟨hc,?_⟩
      change F (Short.rat c) = _
      rw [← he,map_smul,hx,smul_zero]
    have h₃ : Q₀ (Short.rat c) = 0 :=
      (p.proj_zero_iff _).mpr (Submodule.subset_span (Set.mem_range_self (⟨c,hs⟩ : S)))
    exact (smul_eq_zero.mp (h₁.trans h₃)).resolve_left (Nat.cast_ne_zero.mpr hq.ne')

def liftBits (n : ℕ) := ((n^25)^9)^7

omit [Fintype H] in
/-- The local maps are linear, and the triple relations now hold before the
unbounded output map is applied. -/
theorem project_lists (hn : 2 ≤ n) (hd : d ≤ n) (hk : k ≤ n)
    (h : Valid (2^n) U A R) (P : Fin k → V)
    (hp : ∀ x, ∀ c ∈ occ R x, Box (2^n) P (ev (U x) c)) :
    ∃ (Z : H → Map d (Q k)) (D : Map k V),
      (∀ x, ∀ c ∈ occ R x, SmallVec (2^(liftBits n)) (Z x (rat c)) ∧
        D (Z x (rat c)) = ev (U x) c) ∧
      ∀ x y a b c, R x y a b c →
        Z x (rat a) + Z y (rat b) + Z (x+y) (rat c) = 0 := by
  choose Y hY using fun x => lift_map hn hd (U x) P (occ R x)
    (fun _ hc => (occ_valid h hc).1) (hp x)
  have h₁ : n ≤ n^25 := Nat.le_self_pow (by decide) _
  have h₂ : n^25 ≤ (n^25)^9 := Nat.le_self_pow (by decide) _
  have he := h₁.trans h₂
  obtain ⟨Q₀,D,hD,hq⟩ := relation_projection (hn.trans he) (hk.trans he) (read P)
  refine ⟨fun x => Q₀.comp (Y x),D,?_,?_⟩
  · intro x c hc
    exact ⟨(hq _ ((hY _ _ hc).1.bits_mono h₂)).1,
      by rw [LinearMap.comp_apply,← LinearMap.comp_apply,← hD]; exact (hY _ _ hc).2⟩
  · intro x y a b c hr
    obtain ⟨ha,hb,hc⟩ := three_occ (R := R) hr
    have h₃ := small_three (hn.trans h₁) (hY _ _ ha).1 (hY _ _ hb).1 (hY _ _ hc).1
    simp only [LinearMap.comp_apply,← map_add]
    apply (hq _ h₃).2
    rw [map_add,map_add,(hY _ _ ha).2,(hY _ _ hb).2,(hY _ _ hc).2]
    exact (h _ _ _ _ _ hr).2.2.2.2.2.2

#print axioms relation_projection
#print axioms project_lists

end RankBound
end Cyclic.Network
end
