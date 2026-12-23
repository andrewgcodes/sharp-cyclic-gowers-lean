import OrdersPromoteProject

/-! Successive zero-mode projections truncate an arbitrary filtered
model at the cube order and are adjoint to pullback of every test. -/

noncomputable section
namespace Cyclic.Orders.Nil.Model
open MeasureTheory
open scoped Classical
set_option autoImplicit false
variable {d e r k l : ℕ} {G : Model d} {H : Model e} {J : Model r}

def Hom.follow (π : G.Hom H) (ρ : H.Hom J) : G.Hom J where
  toFun x := ρ.toFun (π.toFun x)
  mul x y := by rw [π.mul,ρ.mul]
  level n x hx := ρ.level n _ (π.level n _ hx)
  lattice x hx := ρ.lattice _ (π.lattice x hx)

lemma Hom.follow_induced (π : G.Hom H) (ρ : H.Hom J) :
    (π.follow ρ).induced = ρ.induced ∘ π.induced := by
  funext x
  obtain ⟨y,rfl⟩ := G.project_surjective x
  rfl

lemma Strict.follow {π : G.Hom H} {ρ : H.Hom J} (hπ : Strict π) (hρ : Strict ρ) :
    Strict (π.follow ρ) := by
  refine ⟨hρ.cont.comp hπ.cont,?_,?_⟩
  · intro n x hx
    obtain ⟨y,hy,rfl⟩ := hρ.onto n x hx
    obtain ⟨z,hz,rfl⟩ := hπ.onto n y hy
    exact ⟨z,hz,rfl⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := hρ.lattice x hx
  obtain ⟨z,hz,rfl⟩ := hπ.lattice y hy
  exact ⟨z,hz,rfl⟩

theorem truncate_average (G : Model d) (k : ℕ) (hk : k ≤ G.step) (f : G.Readout)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ (e : ℕ) (H : Model e), H.step = k ∧
      ∃ π : G.Hom H, Strict π ∧ (∀ x, π.toFun x = 0 ↔ G.level (k+1) x) ∧
        ∃ g : H.Readout, (∀ y, ‖g y‖ ≤ 1) ∧ G.meanCube (k+1) f = H.meanCube (k+1) g ∧
          ∀ A : H.Readout, H.pairing g A = G.pairing f (A ∘ π.induced) := by
  generalize he : G.step - k = l
  induction l generalizing d with
  | zero =>
    let π : G.Hom G := ⟨id,fun _ _ => rfl,fun _ _ h => h,fun _ h => h⟩
    have hs : G.step = k := by omega
    have hi : π.induced = id := by
      funext x
      obtain ⟨y,rfl⟩ := G.project_surjective x
      rfl
    refine ⟨_,G,hs,π,⟨continuous_id,fun _ x h => ⟨x,h,rfl⟩,fun x h => ⟨x,h,rfl⟩⟩,
      fun x => ?_,f,hf,rfl,fun A => ?_⟩
    · rw [← hs]
      exact ⟨fun hx => by change x = 0 at hx; rw [hx]; exact G.level_zero _,G.level_end⟩
    rw [hi]; rfl
  | succ l ih =>
    have hs : G.step = k+l+1 := by omega
    let u := G.topAction.mode f 0
    have hu (x) : ‖u x‖ ≤ 1 := G.topAction.mode_bound f hf _ x
    obtain ⟨m,P,hP,π,hπ,hker,v,hv,hmean⟩ := G.truncate_readout (k+l) u (by
      intro z hz x
      rw [← hs] at hz
      simp [u,G.top_mode_level f _ hz,UnitAddTorus.mFourier_zero])
    have hv' (x) : ‖v x‖ ≤ 1 := by
      obtain ⟨y,rfl⟩ := hπ.onto_induced x
      rw [hv]; exact hu _
    obtain ⟨a,U,hU,ρ,hρ,hr,w,hw,hc,hpair⟩ := ih P (by omega) v hv' (by omega)
    refine ⟨a,U,hU,π.follow ρ,hπ.follow hρ,fun x => ?_,w,hw,?_,fun A => ?_⟩
    · change ρ.toFun (π.toFun x) = 0 ↔ _
      rw [hr]
      refine ⟨fun hx => ?_,π.level _ _⟩
      obtain ⟨y,hy,hxy⟩ := hπ.onto _ _ hx
      have hd := (hker (G.mul (G.inv y) x)).mp (by rw [π.mul,π.inv,hxy,P.inv_mul])
      simpa using G.level_mul hy (G.level_mono (show k+1 ≤ k+l+1 by omega) hd)
    · exact (G.top_average_mean (by omega) f hf).trans ((hmean _).trans hc)
    rw [hpair,Hom.follow_induced]
    let C := A.comp ⟨ρ.induced,ρ.continuous_induced hρ.cont⟩
    let D := C.comp ⟨π.induced,π.continuous_induced hπ.cont⟩
    have hi (z x) : D (G.topAction.act z x) = D x := by
      obtain ⟨y,hy,hy'⟩ := G.top_realized z
      rw [hy']
      change C (π.induced (G.leftAction y x)) = C (π.induced x)
      rw [π.induced_action,(hker y).mpr (by rwa [← hs]),P.action_zero]
    have hd := G.topAction.mode_pairing f D 0
    rw [G.topAction.mode_zero_fixed D hi] at hd
    have hp := hπ.pairing_pull v C v.continuous.measurable C.continuous.measurable
    rw [show v ∘ hπ.induced = u from funext hv] at hp
    exact hp.symm.trans hd

#print axioms truncate_average
end Cyclic.Orders.Nil.Model
end
