import U3ShortCoordinatesCore

/-! Uniform coordinate descriptions for the graph and frequency
applications of §3. In the graph case one scales the translated lifts
by p in the horizontal kernel. In the frequency case the original
integral lattice is used directly. -/

noncomputable section
namespace Cyclic.U3.Short
open Finset Module
open Cube (len)
open Predict (graph)
open scoped Classical Pointwise
set_option autoImplicit false

variable {ι : Type} {p n c r : ℕ} {L : Submodule ℤ (ι → ℤ)}

theorem graph_readout {a : ι} (hp : 0 < p) (b : Basis (Fin r) ℤ (K p a L))
    (w : L) (j : ι) :
    (w.val j : ℝ) = ∑ i, ((b i).val j : ℝ) / p * (b.repr (scale p a L w) i : ℝ) := by
  have he := read_axis b (scale p a L w) j
  rw [scale_val] at he
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have he' := congrArg (fun z : ℤ => (z : ℝ)) he
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast] at he'
  apply mul_left_cancel₀ hp'
  rw [← he',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc,mul_div_cancel₀ _ hp',mul_comm]

theorem frequency_readout (p : ℕ) (b : Basis (Fin r) ℤ L) (w : L) (j : ι) :
    (w.val j : ZMod p) = ∑ i, b.repr w i • ((b i).val j : ZMod p) := by
  rw [← read_axis b w j,Int.cast_sum]
  simp only [Int.cast_mul,zsmul_eq_mul]

theorem graph_coordinates : GraphCoordinates := by
  intro ι _ n p c _ hp _ A D ξ u a j L ha hj hL hu hr hdoub hdens hDA hcount
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpos : 0 < len D := lt_of_lt_of_le (by positivity) hdens
  obtain ⟨x₀,h₀⟩ := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp hpos)
  obtain ⟨b,W,_,hw,hb⟩ := widths (K p a L) ((p:ℝ)/32) (by positivity)
  have hdim := (K_rank p a L).trans hr
  let w := fun x => asMem L (u x - u x₀)
  let z := fun x i => b.repr (scale p a L (w x)) i
  have ew (x) (hx : x ∈ D) : (w x).val = u x - u x₀ := asMem_val (hL x hx _ h₀)
  choose v hv using fun i => horizontal_factor hp (b.coord i)
  refine ⟨_,hdim.trans (Nat.mul_le_mul_right _ (cost_ge c)),D,hDA,W,z,
    fun i => -(v i*x₀),v,((ξ x₀).val:ℝ),fun i => ((b i).val j : ℝ) / p,?_,?_,?_,?_,?_,?_⟩
  · exact (div_le_div_of_nonneg_left hp'.le (by positivity) (cost_two c n)).trans hdens
  · exact hw.trans (cost_width hdim hcount)
  · exact (graph_transport D u b x₀ h₀ hL).trans
      (hdoub.trans (mul_le_mul_of_nonneg_right (cost_two c n) (Cube.len_nonneg D)))
  · intro x hx
    apply hb p hp.pos
    intro i
    rw [scale_val,ew x hx, Pi.sub_apply,Int.cast_mul,Int.cast_natCast,Int.cast_sub,abs_mul,
      abs_of_pos hp']
    exact mul_le_mul_of_nonneg_left (hu x hx _ h₀ i) hp'.le
  · intro x hx i
    have h : (z x i : ZMod p) = v i * ((w x).val a : ZMod p) := hv i _
    rw [h, ew x hx, Pi.sub_apply,ha _ hx,ha _ h₀, Int.cast_sub,Int.cast_natCast,
      Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  · intro x hx
    have he := graph_readout hp.pos b (w x) j
    rw [ew x hx,Pi.sub_apply,hj _ hx,hj _ h₀,Int.cast_sub,
      Int.cast_natCast,Int.cast_natCast] at he
    exact sub_eq_iff_eq_add'.mp he

theorem frequency_coordinates : FrequencyCoordinates := by
  intro ι _ n p c _ hp _ S D u a L ha hL hu hr hDS hne hdens hcount
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  obtain ⟨x₀,h₀⟩ := hne
  obtain ⟨b,W,_,hw,hb⟩ := widths L ((p : ℝ)/32) (by positivity)
  let w := fun x => asMem L (u x - u x₀)
  let z := fun x i => b.repr (w x) i
  have ew (x) (hx : x ∈ D) : (w x).val = u x - u x₀ := asMem_val (hL x hx _ h₀)
  refine ⟨_,hr.trans (Nat.mul_le_mul_right _ (cost_ge c)),D,hDS,W,z,x₀,
    fun i => ((b i).val a : ZMod p),?_,hw.trans (cost_width hr hcount),?_,?_⟩
  · exact (div_le_div_of_nonneg_left (Cube.len_nonneg S) (by positivity) (cost_two c n)).trans hdens
  · intro x hx i
    have hh : Inside ((1:ℝ) * (p/32)) (w x).val := by
      intro l
      rw [ew x hx,Pi.sub_apply,Int.cast_sub,one_mul]
      exact hu _ hx _ h₀ l
    exact (hb 1 Nat.one_pos (w x) (by simpa only [Inside,Nat.cast_one] using hh) i).trans_eq (one_mul _)
  · intro x hx
    have he := frequency_readout p b (w x) a
    rw [ew x hx,Pi.sub_apply,ha _ hx,ha _ h₀,Int.cast_sub,Int.cast_natCast,
      Int.cast_natCast,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at he
    exact sub_eq_iff_eq_add'.mp he

#print axioms graph_coordinates
#print axioms frequency_coordinates
end Cyclic.U3.Short
end
