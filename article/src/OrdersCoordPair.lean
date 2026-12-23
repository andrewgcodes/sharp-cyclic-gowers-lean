import OrdersCoordNormalize
import OrdersNetworkPairSpace

/-! The two aligned paths form a periodic polynomial cycle in the
paired group. Its difference slots use the degree saved by centering. -/
noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Finset Sharp.Vertical
open Sharp (Z)
open scoped Classical BigOperators
set_option autoImplicit false
variable {d e p j k : ℕ} {G : Model d} {f g : ℤ → ℝ}

namespace Cycle
variable (g : Cycle G p)

theorem raw_pair_curve (h : ℤ) :
    (Pair.raw G).Curve (fun n => Pair.rawPack G (g.path n) ((g.shift h).path n)) := by
  intro j
  change curveGrading.deg (Pair.weight G j) _
  revert j
  apply Pair.keys
  · intro i
    simp only [Pair.weight_key,Pair.wt,Pair.pack_base]
    exact g.curve i
  intro i
  simp only [Pair.weight_key,Pair.wt,Pair.pack_diff]
  exact g.shift_lower h i.val

theorem pair_curve (h : ℤ) :
    (Pair.H G).Curve (fun n => Pair.pack G (g.path n) ((g.shift h).path n)) :=
  (Pair.raw G).decode_curve (g.raw_pair_curve h)

def pair (h : ℤ) : Cycle (Pair.H G) p where
  path n := Pair.pack G (g.path n) ((g.shift h).path n)
  curve := g.pair_curve h
  zero := by
    apply Pair.joint_injective G
    · rw [Pair.pack_left,g.zero,Model.Hom.zero]
    rw [Pair.pack_right G (g.shift_agree h 0),(g.shift h).zero,Model.Hom.zero]
  periodic := by
    intro n m he
    rw [Pair.equiv_iff,Pair.pack_left,Pair.pack_left,
      Pair.pack_right G (g.shift_agree h n),Pair.pack_right G (g.shift_agree h m)]
    exact ⟨g.periodic n m he,(g.shift h).periodic n m he⟩

lemma pair_path (h n : ℤ) :
    (g.pair h).path n = Pair.pack G (g.path n) ((g.shift h).path n) := rfl

theorem pair_left (h n : ℤ) : (Pair.left G).toFun ((g.pair h).path n) = g.path n :=
  Pair.pack_left G _ _

theorem pair_right (h n : ℤ) :
    (Pair.right G).toFun ((g.pair h).path n) = (g.shift h).path n :=
  Pair.pack_right G (g.shift_agree h n)

theorem pair_fst (h n : ℤ) :
    Pair.fst G ((Pair.H G).project ((g.pair h).path n)) = G.project (g.path n) := by
  rw [Pair.fst_project,g.pair_left]

theorem pair_snd (h n : ℤ) :
    G.leftAction (g.x h) (Pair.snd G ((Pair.H G).project ((g.pair h).path n))) =
      G.project (g.path (n+h)) := by
  rw [Pair.snd_project,g.pair_right,G.leftAction_project,g.shift_project]

theorem pair_rep_snd [NeZero p] (h : ℤ) (n : ZMod p) :
    G.leftAction (g.x h) (Pair.snd G ((Pair.H G).project ((g.pair h).rep n))) =
      G.project (g.rep (n+h)) := by
  rw [rep,g.pair_snd,rep]
  exact G.project_eq.mpr (g.periodic _ _ (by simp))

#print axioms raw_pair_curve
#print axioms pair
#print axioms pair_fst
#print axioms pair_rep_snd
end Cycle
end Cyclic.Orders.Nil.Balance
