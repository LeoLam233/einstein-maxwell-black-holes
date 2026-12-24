import TOD2_CORNER_GNC_ACTUAL_SHEET_FILTRATION_FINITE_SUM

/-! Read one genuine top transverse derivative from its factored
Taylor order. A smooth order-zero factor contributes only its
value on the original sheet. -/
namespace EMClassification.WedgeEdge
open Set Filter
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

theorem gnc_actual_radial_word_top_smooth_multiplier
    (f g:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O) (n:ℕ)
    (F:ContDiffOn ℝ ∞ f O) (G:ContDiffOn ℝ ∞ g O)
    (B:gncRealSheetVanishBelow O g n)
    (x:SpaceTimeModel) (hx:x∈O) (x0:axisRead 1 x=0) :
    gncActualRealRadialWord n (f*g) x=f x*gncActualRealRadialWord n g x := by
  rw [←gnc_actual_radial_profile_reads_actual_sheet_word (f*g) O o (F.mul G) x hx,
    ←gnc_actual_radial_profile_reads_actual_sheet_word g O o G x hx]
  let u := fun r=>f (gncRadialAffine x r)
  let v := fun r=>g (gncRadialAffine x r)
  have U : ContDiffAt ℝ n u 0 := (gnc_actual_radial_profile_smoothAt f O o F x hx).of_le (by simp)
  have V : ContDiffAt ℝ n v 0 := (gnc_actual_radial_profile_smoothAt g O o G x hx).of_le (by simp)
  change iteratedDeriv n (u*v) 0=f x*iteratedDeriv n v 0
  rw [iteratedDeriv_mul U V,Finset.sum_eq_single 0]
  · simp [u,gncRadialAffine]
  · intro i hi j
    have T : n-i<n := by have p:=Finset.mem_range.mp hi; omega
    have E : iteratedDeriv (n-i) v 0=0 := by
      rw [gnc_actual_radial_profile_reads_actual_sheet_word g O o G x hx]
      exact B x hx x0 _ T
    rw [E,mul_zero]
  · intro H
    exact (H (Finset.mem_range.mpr (by omega))).elim

theorem gnc_actual_real_radial_word_sub
    (f g:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (F:ContDiffOn ℝ ∞ f O) (G:ContDiffOn ℝ ∞ g O) (n:ℕ) (x:SpaceTimeModel) (hx:x∈O) :
    gncActualRealRadialWord n (fun z=>f z-g z) x=
    gncActualRealRadialWord n f x-gncActualRealRadialWord n g x := by
  have E : (fun z=>f z-g z)=(fun z=>f z+(-1)*g z) := by funext z;ring
  rw [E]
  have Y := gnc_actual_real_radial_word_add f (fun z=>(-1:ℝ)*g z) O o F
    (contDiffOn_const.mul G) n hx
  change _=gncActualRealRadialWord n f x+gncActualRealRadialWord n (fun z=>(-1:ℝ)*g z) x at Y
  rw [Y]
  have W := gnc_actual_real_radial_word_scale (-1) g O o G n hx
  change _=(-1)*gncActualRealRadialWord n g x at W
  rw [W]
  ring

theorem gnc_actual_real_radial_word_zero (n:ℕ) :
    gncActualRealRadialWord n (fun _=>0)=fun _=>0 := by
  induction n with
  | zero => rfl
  | succ n IH =>
    funext x
    change chartPartial (gncActualRealRadialWord n (fun _=>0)) x 1=0
    rw [IH]
    simp [chartPartial]

theorem gnc_actual_real_radial_word_finite_sum
    {ι:Type*} (s:Finset ι) (u:ι→SpaceTimeModel→ℝ)
    (O:Set SpaceTimeModel) (o:IsOpen O)
    (U:∀ i∈s,ContDiffOn ℝ ∞ (u i) O) (n:ℕ) (x:SpaceTimeModel) (hx:x∈O) :
    gncActualRealRadialWord n (fun z=>∑ i∈s,u i z) x=
      ∑ i∈s,gncActualRealRadialWord n (u i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,gnc_actual_real_radial_word_zero]
  | insert i s hi IH =>
    have A := U i (Finset.mem_insert_self i s)
    have Us (j:ι) (hj:j∈s) := U j (Finset.mem_insert_of_mem hj)
    have SU : ContDiffOn ℝ ∞ (fun z=>∑ j∈s,u j z) O := by
      simpa only [Finset.sum_apply] using ContDiffOn.sum Us
    simp only [Finset.sum_insert hi]
    have E := gnc_actual_real_radial_word_add (u i) (fun z=>∑ j∈s,u j z) O o A SU n hx
    change _=gncActualRealRadialWord n (u i) x+gncActualRealRadialWord n (fun z=>∑ j∈s,u j z) x at E
    rw [E,IH Us]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_radial_word_top_smooth_multiplier
#print axioms EMClassification.WedgeEdge.gnc_actual_real_radial_word_sub
#print axioms EMClassification.WedgeEdge.gnc_actual_real_radial_word_finite_sum