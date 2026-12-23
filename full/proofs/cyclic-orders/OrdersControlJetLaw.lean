import OrdersControlJet
import OrdersControlJetDegree
import OrdersShortRawModel

/-! A clock and a moving polynomial, with the shift determined by
the clock of the right factor. -/
noncomputable section
namespace Cyclic.Orders.Nil.Period
open Cyclic.Sharp.Balance (Word)
set_option autoImplicit false
variable {d : ℕ} (G : Model d)

def join (x y : Jet G) := pack G (clock G x + clock G y)
  (fun t => G.mul (value G x (t+clock G y)) (value G y t))

@[simp] lemma clock_join (x y : Jet G) : clock G (join G x y) = clock G x + clock G y :=
  clock_pack _ _ _

lemma value_join (x y : Jet G) (t : ℝ) : value G (join G x y) t =
    G.mul (value G x (t+clock G y)) (value G y t) :=
  value_pack G (((value_lower G x).shift _).mul (value_lower G y)) _ _

@[simp] lemma zero_join (x : Jet G) : join G 0 x = x :=
  ext_jet G (by simp) fun t => by simp [value_join]
@[simp] lemma join_zero (x : Jet G) : join G x 0 = x :=
  ext_jet G (by simp) fun t => by simp [value_join]

lemma join_assoc (x y z : Jet G) : join G (join G x y) z = join G x (join G y z) := by
  apply ext_jet G (by simp [add_assoc])
  intro t
  simp only [value_join,clock_join,G.assoc,add_assoc,add_comm (clock G z) (clock G y)]

lemma join_integral {x y : Jet G} (hx : integral x) (hy : integral y) :
    integral (join G x y) := by
  obtain ⟨a,ha⟩ : ∃ a : ℤ, clock G x = a := hx _
  obtain ⟨b,hb⟩ : ∃ b : ℤ, clock G y = b := hy _
  refine integral_pack G ⟨a+b,by rw [ha,hb,Int.cast_add]⟩ ?_
  intro n
  apply G.mul_integral
  · rw [hb,← Int.cast_natCast,← Int.cast_add]
    exact integral_value G hx _
  rw [← Int.cast_natCast]
  exact integral_value G hy _

lemma axis_sum (i : Fin (dim G)) (s t : ℝ) : axis i (s+t) = axis i s + axis i t := by
  funext j
  by_cases h : j=i <;> simp [axis,h]

lemma value_sum (x y : Jet G) (t : ℝ) : value G (x+y) t = value G x t + value G y t := by
  funext i
  simp [value,curve,terms,add_mul,Finset.sum_add_distrib]

lemma value_axis_support (s t : ℝ) {a : Fin (dim G)} {i : Fin d}
    (h : value G (axis a s) t i ≠ 0) : ∃ j, key G (some ⟨i,j⟩) = a := by
  by_contra! he
  exact h (by simp [value,curve,terms,axis,he])

lemma join_axis (a : Fin (dim G)) (s t : ℝ) :
    join G (axis a s) (axis a t) = axis a (s+t) := by
  rw [axis_sum]
  refine ext_jet G (by rw [clock_join];rfl) fun u => ?_
  rw [value_join,value_sum,G.ordered]
  · by_cases ha : key G none = a
    · have hz (b : ℝ) : value G (axis a s) b = 0 := by
        funext i
        by_contra h
        obtain ⟨j,hj⟩ := value_axis_support G _ _ h
        cases (order G).symm.injective (ha.trans hj.symm)
      rw [hz,hz]
    rw [show clock G (axis a t) = 0 from if_neg ha,add_zero]
  intro i j hi hj
  obtain ⟨l,hl⟩ := value_axis_support G _ _ hi
  obtain ⟨k,hk⟩ := value_axis_support G _ _ hj
  have he := (order G).symm.injective (hl.trans hk.symm)
  exact le_of_eq (congrArg Sigma.fst (Option.some.inj he))

lemma value_deg {a : Jet G → Jet G → ℝ} (ha : Deg (weight G) 1 (fun x y t => t + a x y))
    {p : Jet G → Jet G → Jet G}
    (hp : ∀ j, Word (weight G) (weight G j) (fun x y => p x y j)) (i : Fin d) :
    Deg (weight G) (G.w i) (fun x y t => value G (p x y) (t+a x y) i) := by
  apply Deg.sum (s := Finset.univ) (F := fun (j : Fin (G.w i)) x y t => terms G (p x y) i j * bin j (t+a x y))
  intro j _
  have hj := hp (key G (some ⟨i,j⟩))
  rw [weight_key,wt] at hj
  exact ((Deg.term hj).mul (ha.choose j)).mono (by omega)

lemma join_word (a : Fin (dim G)) :
    Word (weight G) (weight G a) (fun x y => join G x y a) := by
  apply keys G (P := fun a => Word (weight G) (weight G a) (fun x y => join G x y a)) _ _ a
  · change Word _ _ (fun x y => clock G (join G x y))
    simp only [clock_join]
    exact (Word.fst _).add (Word.snd _)
  intro i j
  have hc : Deg (weight G) 1 (fun _ y _ => clock G y) := by
    have ht := Word.snd (w := weight G) (key G none)
    rw [weight_key,wt] at ht
    exact .term ht
  have ha := value_deg G (a := fun _ y => clock G y) (Deg.time.add hc)
    (p := fun x _ => x) Word.fst
  have hb := value_deg G (a := fun _ _ => 0) (Deg.time.add Deg.zero)
    (p := fun _ y => y) Word.snd
  simp only [add_zero] at hb
  have hh := Deg.prod (G := G) (a := fun x y t => value G x (t+clock G y))
    (b := fun _ y t => value G y t) ha hb i
  rw [weight_key,wt]
  change Word _ _ (fun x y => terms G (join G x y) i j)
  simp only [join,terms_pack]
  exact hh.coefficient j

def raw : Raw (dim G) where
  step := max 1 G.step
  w := weight G
  positive := positive G
  degree := degree G
  sorted := sorted G
  mul := join G
  assoc := join_assoc G
  axis_add := join_axis G
  law a := by simpa only [join_zero,zero_join,Pi.zero_apply,add_zero] using (join_word G a).mixed
  mul_integral := join_integral G

def H := (raw G).model
theorem step_eq : (H G).step = max 1 G.step := rfl

#print axioms value_join
#print axioms raw
#print axioms H
end Cyclic.Orders.Nil.Period
