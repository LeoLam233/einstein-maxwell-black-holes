import TOD6_OTHER_END_ACTUAL_A_GENUINE_SMOOTH_NORMALIZED_CUT_EQUATION_OWNING_ITS_TRUE_NONZERO_VERTICAL_DERIVATIVE_GIVES_THE_EXACT_FULLY_SMOOTH_SCREEN_HEIGHT_GERM_OF_THE_SAME_PHYSICAL_SECTION
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Differentiability of the original material recut suffices: its tangent
graph annihilates the smooth defining covector. If the vertical column also
vanished on that covector, the *whole* physical covector would vanish.
The implicit function consequently gives the same height, at every positive
radius, even if the projection of the section to the orbit space is critical. -/
theorem a_differentiable_positive_material_graph_in_the_actual_regular_zero_sheet_is_smooth_and_its_real_vertical_column_is_transverse
    (h:E→ℝ)(x:E)(F:E×ℝ→ℝ)
    (hd:DifferentiableAt ℝ h x)(fs:ContDiffAt ℝ ∞ F (x,h x))
    (sub:fderiv ℝ F (x,h x)≠0)(eq:∀ᶠ y in 𝓝 x,F (y,h y)=0):
    fderiv ℝ F (x,h x) (0,1)≠0 ∧ ContDiffAt ℝ ∞ h x:=by
  let H:=fderiv ℝ h x
  let L:=fderiv ℝ F (x,h x)
  let G:E→E×ℝ:=fun y=>(y,h y)
  let B:E→L[ℝ]E×ℝ:=(ContinuousLinearMap.id ℝ E).prod H
  have dG:HasFDerivAt G B x:=(hasFDerivAt_id x).prodMk hd.hasFDerivAt
  have dF:HasFDerivAt F L (G x):=(fs.differentiableAt (by simp)).hasFDerivAt
  have same : (F ∘ G) =ᶠ[𝓝 x] (fun _ : E => (0:ℝ)) := eq
  have zd:HasFDerivAt (F ∘ G) (0:E→L[ℝ]ℝ) x:=
    (hasFDerivAt_const (c:= (0:ℝ)) x).congr_of_eventuallyEq same
  have kill:L.comp B=0:=(dF.comp x dG).unique zd
  have row (a:E): L (a,H a)=0:=DFunLike.congr_fun kill a
  have vertical : L (0,1) ≠ 0 := by
    intro bad
    apply sub
    change L=0
    apply ContinuousLinearMap.ext
    rintro ⟨a,b⟩
    have split:((a,b):E×ℝ)=(a,H a)+(b-H a) • ((0:E),(1:ℝ)):=by
      ext <;> simp <;> ring
    change L (a,b)=0
    rw [split,map_add,map_smul,row,bad,smul_zero,add_zero]
  have at₀:F (x,h x)=0:=eq.self_of_nhds
  let S : Set (E×ℝ) := {z | F z=0}
  obtain ⟨b,_,bs,level⟩:=
    EMClassification.a_full_smooth_true_transverse_defining_equation_produces_the_exact_native_generator_time_as_a_smooth_germ_over_the_two_actual_screen_coordinates
      S x (h x) F fs at₀ vertical (Eventually.of_forall fun _=>Iff.rfl)
  have gc:ContinuousAt G x:=dG.continuousAt
  have loc:∀ᶠ y in 𝓝 x,G y∈S ↔ (G y).2=b (G y).1:=gc.tendsto.eventually level
  have r:h=ᶠ[𝓝 x]b:=by
    filter_upwards [eq,loc] with y zero reg
    exact reg.mp zero
  exact ⟨vertical,bs.congr_of_eventuallyEq r⟩

/-- In the same actual smooth spacetime coordinates the old section is
written p₀ = b(p_spatial).  Its pullback by the genuine change of spacetime
chart is regular, since that chart reaches the time unit in its derivative;
the old height does not contribute on this unit. -/
theorem the_actual_positive_material_recut_is_smooth_in_its_own_coordinates_from_the_same_smooth_physical_chart_change_and_the_old_section_graph
    {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V]
    (h:E→ℝ)(x:E)(W:E×ℝ→ℝ×V)(b:V→ℝ)
    (hd:DifferentiableAt ℝ h x)(sm:ContDiffAt ℝ ∞ W (x,h x))
    (work:ContDiffAt ℝ ∞ b (W (x,h x)).2)
    (onto:Surjective (fderiv ℝ W (x,h x)))
    (eq:∀ᶠ y in 𝓝 x,(W (y,h y)).1=b (W (y,h y)).2):
    let d:=fun q:E×ℝ=>(W q).1-b (W q).2
    fderiv ℝ d (x,h x) (0,1)≠0 ∧ ContDiffAt ℝ ∞ h x:=by
  intro d
  let p: E×ℝ := (x,h x)
  have w₁:ContDiffAt ℝ ∞ (Prod.fst ∘ W) p:=contDiffAt_fst.comp p sm
  have w₂:ContDiffAt ℝ ∞ (Prod.snd ∘ W) p:=contDiffAt_snd.comp p sm
  have B:ContDiffAt ℝ ∞ (b ∘ (Prod.snd ∘ W)) p:=work.comp p w₂
  have reg:ContDiffAt ℝ ∞ d p:=w₁.sub B
  have dW:HasFDerivAt W (fderiv ℝ W p) p:=(sm.differentiableAt (by simp)).hasFDerivAt
  have fstOuter : HasFDerivAt (Prod.fst:ℝ×V→ℝ) (ContinuousLinearMap.fst ℝ ℝ V) (W p) := hasFDerivAt_fst
  have sndOuter : HasFDerivAt (Prod.snd:ℝ×V→V) (ContinuousLinearMap.snd ℝ ℝ V) (W p) := hasFDerivAt_snd
  have fstD:=fstOuter.comp p dW
  have sndD:=sndOuter.comp p dW
  have dB:=((work.differentiableAt (by simp)).hasFDerivAt).comp p sndD
  have dF:HasFDerivAt d
      (((ContinuousLinearMap.fst ℝ ℝ V).comp (fderiv ℝ W p))-
        (fderiv ℝ b (W p).2).comp ((ContinuousLinearMap.snd ℝ ℝ V).comp (fderiv ℝ W p))) p:=
    fstD.sub dB
  have nz:fderiv ℝ d p≠0:=by
    obtain ⟨v,hv⟩:=onto ((1:ℝ),(0:V))
    intro bad
    have a:=DFunLike.congr_fun (bad.symm.trans dF.fderiv) v
    change (0:ℝ)=(fderiv ℝ W p v).1-(fderiv ℝ b (W p).2) (fderiv ℝ W p v).2 at a
    rw [hv] at a
    simp at a
  apply a_differentiable_positive_material_graph_in_the_actual_regular_zero_sheet_is_smooth_and_its_real_vertical_column_is_transverse h x d hd reg nz
  exact eq.mono fun _ hw=>sub_eq_zero.mpr hw
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_differentiable_positive_material_graph_in_the_actual_regular_zero_sheet_is_smooth_and_its_real_vertical_column_is_transverse
#print axioms EMClassification.C30RSeatEnds.the_actual_positive_material_recut_is_smooth_in_its_own_coordinates_from_the_same_smooth_physical_chart_change_and_the_old_section_graph
