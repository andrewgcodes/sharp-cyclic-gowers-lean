import SharpControlAdaptedLaw
import SharpCoordPeriod

/-! The distinguished coordinate is a primitive layer character. Its
leading coefficient is integral whenever the original character hits
and the prime period exceeds the fixed multiplier. -/
noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Vertical
set_option autoImplicit false
variable {d p : ℕ} {G : Model d} {L : Test G}

def ReducedLaw (G : Model d) (i : Fin d) :=
  Cross G.w (G.w i - 1) (fun x y => G.mul x y i - (x i + y i))

lemma axis_pair (i : Fin d) (x : Vec d) : pairing (Pi.single i 1) x = x i := by
  simp [pairing,Pi.single_apply]

namespace ReducedLaw
variable {i : Fin d} (h : ReducedLaw G i)

include h in
lemma comm_zero (a b : Fin d) (he : G.w a + G.w b = G.w i) :
    G.comm (axis a 1) (axis b 1) i = 0 := by
  have ha := G.axis_level a 1
  have hb := G.axis_level b 1
  have hp := G.positive i
  have hx := G.cross_vanish h ha hb (by omega)
  have hy := G.cross_vanish h hb ha (by omega)
  have hc := G.mul_low (G.level_comm ha hb) (G.level_one (G.mul (axis b 1) (axis a 1))) i (by omega)
  have hk (x y : Vec d) : G.mul (G.comm x y) (G.mul y x) = G.mul x y :=
    G.inv_mul_cancel_right _ _
  rw [hk] at hc
  linarith

def test (h : ReducedLaw G i) : Test G where
  k := G.w i
  pos := G.positive i
  le := G.degree i
  l := Pi.single i 1
  ne := fun he => by simpa using congrFun he i
  support j he := Pi.single_eq_of_ne (ne_of_apply_ne G.w he) _
  kills a b he := (axis_pair _ _).trans (h.comm_zero a b he)

include h in
lemma period (g : Cycle G p) : ∃ m : ℤ, (p:ℝ) * lead (G.w i) g.path i = m := by
  obtain ⟨m,hm⟩ := h.test.period_value g
  exact ⟨m,by change (p:ℝ) * pairing (Pi.single i 1) _ = _ at hm; rwa [axis_pair] at hm⟩

end ReducedLaw

lemma coprime_cancel {c : ℤ} {x : ℝ} (hc : c ≠ 0) (hp : Nat.Prime p)
    (hlt : c.natAbs < p) (ha : ∃ a : ℤ, (p:ℝ) * x = a) (hb : ∃ b : ℤ, (c:ℝ) * x = b) :
    ∃ z : ℤ, x = z := by
  have hcop : IsCoprime (p:ℤ) c := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,hp.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hc) hlt
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨u,v,he⟩ := hcop
  have he' : (u:ℝ) * p + v * c = 1 := by exact_mod_cast he
  refine ⟨u*a+v*b,?_⟩
  rw [Int.cast_add,Int.cast_mul,Int.cast_mul,← ha,← hb,← mul_assoc,← mul_assoc,← add_mul,he',one_mul]

namespace Adapted
variable (A : Adapted L)

lemma reduced : ReducedLaw A.frame.model A.i := by
  change Cross G.w (G.w A.i - 1) (fun x y => A.frame.op x y A.i - (x A.i + y A.i))
  rw [A.weight]
  exact A.cross

lemma leading (g : Cycle G p) : L.value g.path =
    A.c * lead (A.frame.model.w A.i) (A.frame.changeCycle g).path A.i := by
  change pairing L.l (lead L.k g.path) =
    A.c * lead (G.w A.i) (fun n => A.frame.decode (g.path n)) A.i
  rw [A.weight]
  have hk : L.k = 1 ∨ L.k = 2 ∨ L.k = 3 := by
    have := L.pos
    have := L.le
    omega
  rcases hk with hk|hk|hk <;>
    simp only [hk,lead,map_sub,map_add,map_smul,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul] <;> simp only [A.pair_decode] <;> ring

lemma hit (g : Cycle G p) (hp : Nat.Prime p) (hlt : A.c.natAbs < p) (hg : L.hit g.path) :
    ∃ z : ℤ, lead (A.frame.model.w A.i) (A.frame.changeCycle g).path A.i = z := by
  unfold Test.hit at hg
  rw [A.leading] at hg
  exact coprime_cancel A.ne hp hlt (A.reduced.period _) hg

#print axioms hit
end Adapted
end Cyclic.Sharp.Balance
