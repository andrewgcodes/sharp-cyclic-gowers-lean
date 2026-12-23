import OrdersLayersLive

/-! Kill the connected kernel of the chosen top character. Its
quotient has last layer of dimension at most one, retains every
recorded covector, and the live estimates survive the strict map. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Module
open Sharp (eps Z)
set_option autoImplicit false
variable {d e k r n R B : ℕ} {G : Model d} {Q : Model e}

theorem Frame.select_last (A : Frame G (G.layerQ k) r) (hk : 1 ≤ k)
    (F : G.Readout) (hf : ∀ x, ‖F x‖ ≤ 1) (hn : 2 ≤ n)
    (h : eps n ≤ ‖G.meanCube (k+1) F‖) :
    ∃ χ, eps (3*n) ≤ ‖G.meanCube (k+1) (A.mode F χ)‖ := by
  have ha : A.action.RealizedAt ((k+1)-1) := by
    intro z
    obtain ⟨x,hx,he⟩ := A.act_left z
    rw [G.log_mem_layerQ] at hx
    exact ⟨x,hx,congrFun he⟩
  apply A.action.edge_selection (by omega) F hf hn
  rw [A.action.edgeMean_eq ha]
  exact h

namespace Layers

theorem Live.strict (h : Live k k n R G)
    {π : G.Hom Q} (hπ : Model.Strict π) (hk : (π.logQ hπ.cont).ker ≤ G.layerQ k) :
    Live k k n R Q := by
  constructor
  · intro i hi hi'
    rw [← hπ.map_layerQ]
    exact (Submodule.finrank_map_le _ _).trans (h.dim i hi hi')
  · exact h.centralizer.descend _ hπ.cont hπ.logQ_surjective (hπ.map_layerQ _)
  have he := h.recorded.descend _ hπ.cont hπ.logQ_surjective hk (hπ.map_layerQ _)
  rwa [hπ.map_layerQ] at he

theorem Live.factor_last (h : Live k k n R G) (hs : G.step = k)
    {J : Submodule ℚ (VecQ d)}
    (A : Frame G (G.layerQ k) r) (χ : Z r)
    (hc : ∀ x y, G.log x ∈ realSpace J → G.log (G.comm x y) ∈ realSpace (A.ker χ))
    (hj : finrank ℚ (VecQ d ⧸ J) ≤ B)
    (F : G.Readout) (hf : ∀ x, ‖F x‖ ≤ 1)
    (hm : eps (3*(R*n)) ≤ ‖G.meanCube (k+1) (A.mode F χ)‖) :
    ∃ (e : ℕ) (Q : Model e), Q.step = k ∧ Live k k n R Q ∧
      finrank ℚ (Q.layerQ k) ≤ 1 ∧ Q.NearCenter B ∧
      ∃ b : Q.Readout, (∀ x, ‖b x‖ ≤ 1) ∧ eps (3*(R*n)) ≤ ‖Q.meanCube (k+1) b‖ ∧
        ∀ C, Compressed Q b k n C → Compressed G F k n C := by
  obtain ⟨e,Q,hq,_,π,hπ,hker,b,hb⟩ := G.factor_readout _
    (A.ker_ideal χ) (A.mode F χ) (A.mode_invariant F χ)
  have hk : (π.logQ hπ.cont).ker ≤ G.layerQ k := by
    rw [π.ker_logQ_eq hπ.cont hker]
    exact A.ker_le _
  refine ⟨e,Q,hq.trans hs,h.strict hπ hk,?_,
    ⟨_,hπ.central_image hker hc,(hπ.codim_map_le _).trans hj⟩,b,?_,?_,
    fun _ hcap => A.action.capture_exact F χ (hπ.pull_exact hb hcap)⟩
  · have hd := hπ.layerQ_dim hker k
    rw [inf_eq_left.mpr (A.ker_le χ)] at hd
    have := A.ker_dim χ
    omega
  · intro y
    obtain ⟨x,rfl⟩ := hπ.onto_induced y
    rw [hb]
    exact A.action.mode_bound F hf χ _
  · rw [← hπ.meanCube_pull _ _ b.continuous.measurable,
      show b ∘ hπ.induced = (A.mode F χ : G.Space → ℂ) from funext hb]
    exact hm

theorem Live.last_profile (h : Live k k n R G) (hs : G.step = k)
    {W : Submodule ℚ (VecQ d)} (hR : R ≤ B)
    (hd : finrank ℚ (VecQ d ⧸ W) ≤ B*n^(k-1)) :
    G.Profile W (fun i => B*n^(k-i)) := by
  intro i hi
  by_cases h1 : i = 1
  · subst i
    exact (Submodule.finrank_le _).trans hd
  by_cases hi' : i ≤ k
  · exact (Submodule.finrank_map_le _ _).trans
      ((h.dim _ (by omega) hi').trans (Nat.mul_le_mul_right _ hR))
  have he : G.layerQ i = ⊥ := bot_unique
    ((G.layerQ_antitone (show G.step+1 ≤ i by omega)).trans_eq G.layerQ_end)
  rw [he,Submodule.map_bot,finrank_bot]
  exact Nat.zero_le _

theorem Live.last_cost (h : Live k k n R G) (hs : G.step = k)
    (hd : finrank ℚ (G.layerQ k) ≤ 1)
    {W : Submodule ℚ (VecQ d)} (hw : G.Central W)
    (hc : finrank ℚ (VecQ d ⧸ W) ≤ B*n^(k-1)) :
    G.JointCost W ((2*B+2*R)*n^(k-1)) := by
  obtain ⟨ι,t,b,c,hc',hb,he⟩ := h.recorded
  have hj := Model.jointCost_recorded hw.bracketQ_zero (G.top_layer_central hs).bracketQ_zero hd
    (b := b) (fun x hx h' => (he x).mpr ⟨hx,h'⟩) hb
  apply hj.mono
  rw [add_mul,mul_assoc,mul_assoc 2 R]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hc) (Nat.mul_le_mul_left _ hc')

#print axioms Live.factor_last
#print axioms Live.last_cost
end Layers
end Cyclic.Orders.Nil
end
