import OrdersOrderedMetricErr
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Ordered
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false

variable {H U V W : Type} {m r n j l L K : ℕ}

variable [AddCommGroup H] [AddCommGroup V] [AddCommGroup U] [Module ℚ V] [Module ℚ U]
variable {F G : H → V}

theorem ShortX.zero : ShortX L n (0 : H → V) :=
  ⟨0,Nat.zero_le _,0,0,Regular.zero,fun _ =>
    ⟨1,0,by decide,by exact Nat.one_le_pow _ _ (by decide),
      fun i => Fin.elim0 i,funext fun i => Fin.elim0 i⟩,fun _ => rfl⟩

theorem ShortX.mono (hf : ShortX L n F) (hn : n ≤ j) (hL : L ≤ K) : ShortX K j F := by
  obtain ⟨d,hd,Y,M,hY,hy,h⟩ := hf
  exact ⟨d,hd.trans hL,Y,M,hY.mono hn,fun x => (hy x).bits_mono hL,h⟩

theorem ShortX.map (hf : ShortX L n F) (A : V →ₗ[ℚ] U) :
    ShortX L n (fun x => A (F x)) := by
  obtain ⟨d,hd,Y,M,hY,hy,h⟩ := hf
  exact ⟨d,hd,Y,A.comp M,hY,hy,fun x => congrArg A (h x)⟩

theorem ShortX.prod {G : H → U} (hf : ShortX L n F) (hg : ShortX K j G) :
    ShortX (L+K) (n+j) (fun x => (F x,G x)) := by
  obtain ⟨d,hd,Y,M,hY,hy,h⟩ := hf
  obtain ⟨e,he,Z,N,hZ,hz,g⟩ := hg
  let A : (Fin (d+e) → ℚ) →ₗ[ℚ] (Fin d → ℚ) :=
    LinearMap.pi (fun i => LinearMap.proj (Fin.castAdd e i))
  let B : (Fin (d+e) → ℚ) →ₗ[ℚ] (Fin e → ℚ) :=
    LinearMap.pi (fun i => LinearMap.proj (Fin.natAdd d i))
  refine ⟨d+e,Nat.add_le_add hd he,_,(M.comp A).prod (N.comp B),
    append_regular hY hZ,fun x => append_small (hy x) (hz x),fun x => ?_⟩
  have ha : A (Fin.append (Y x) (Z x)) = Y x := funext fun i => Fin.append_left _ _ _
  have hb : B (Fin.append (Y x) (Z x)) = Z x := funext fun i => Fin.append_right _ _ _
  exact Prod.ext ((h x).trans (congrArg M ha.symm)) ((g x).trans (congrArg N hb.symm))

theorem ShortX.add (hf : ShortX L n F) (hg : ShortX K j G) :
    ShortX (L+K) (n+j) (F+G) :=
  (hf.prod hg).map (LinearMap.fst ℚ V V + LinearMap.snd ℚ V V)

theorem ShortX.sub (hf : ShortX L n F) (hg : ShortX K j G) :
    ShortX (L+K) (n+j) (F-G) :=
  (hf.prod hg).map (LinearMap.fst ℚ V V - LinearMap.snd ℚ V V)

variable {Q R S : V → Prop} {f g : H → Row r H V}

theorem Base.mono (hf : Base r n L Q f) (hn : n ≤ j) (hL : L ≤ K)
    (hq : ∀ x, Q x → R x) : Base r j K R f :=
  ⟨hf.1.mono hn hL,liftOK hf.2 hn id (fun _ _ => rfl) (fun _ _ => trivial)
    (fun _ hv x => hq _ (hv x))⟩

theorem Base.zero (hq : Q 0) : Base r n L Q (0 : H → Row r H V) :=
  ⟨ShortX.zero, PrefixOK.zero trivial (fun _ => hq)⟩

theorem Base.add (hf : Base r n L Q f) (hg : Base r j K R g)
    (h : ∀ x y, Q x → R y → S (x+y)) : Base r (n+j) (L+K) S (f+g) :=
  ⟨hf.1.add hg.1,PrefixOK.combine hf.2 hg.2 le_rfl (· + ·)
    (by intro a b c d;dsimp only;abel) (fun _ _ _ _ => trivial)
    (fun _ _ ha hb x => h _ _ (ha x) (hb x))⟩

theorem Base.sub (hf : Base r n L Q f) (hg : Base r j K R g)
    (h : ∀ x y, Q x → R y → S (x-y)) : Base r (n+j) (L+K) S (f-g) :=
  ⟨hf.1.sub hg.1,PrefixOK.combine hf.2 hg.2 le_rfl (· - ·)
    (by intro a b c d;dsimp only;abel) (fun _ _ _ _ => trivial)
    (fun _ _ ha hb x => h _ _ (ha x) (hb x))⟩

theorem Base.map {P : U → Prop} (hf : Base r n L Q f)
    (A : V →ₗ[ℚ] U) (h : ∀ v, Q v → P (A v)) :
    Base r n L P (fun x z => A (f x z)) := by
  let L' : Row r H V →ₗ[ℚ] Row r H U :=
    LinearMap.pi fun z => A.comp (LinearMap.proj z)
  refine ⟨hf.1.map L',?_⟩
  exact liftOK hf.2 le_rfl (fun g x => A (g x))
    (fun _ _ => funext fun _ => map_sub _ _ _) (fun _ _ => trivial)
    (fun _ hv x => h _ (hv x))

end Cyclic.Orders.Coefficients
end
