import C30RSeatEndsAOneSidedDifferentiableMaterialHeightWhoseActualPositiveGraphLiesOnTheSmoothRegularSectionIsItselfSmoothAndTransverseInTheOriginalFourDimensionalRoomR2
import TOD6_OTHER_END_ACTUAL_C30R_THE_ONE_SECTION_FROM_THE_ORIGINAL_MARKED_CUT_CARRIES_ALL_COORIENTED_SMOOTH_INTERIOR_GERMS_ITS_OWN_PROPER_PROJECTION_AND_ONE_TRUE_POSITIVE_REMOTE_BRANCH_WITH_ITS_ENTIRE_MIXED_FINITE_EDGE_R2

open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]

/-- The four-dimensional change of room has an actual smooth inverse. Its
derivative is onto without any hypothesis about the projected orbit map. -/
private theorem written_change_onto {X Y:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
    [NormedAddCommGroup Y][NormedSpace ℝ Y]
    (a:OpenPartialHomeomorph X Y)(x:X)(atx:x∈a.source)
    (f:DifferentiableAt ℝ a x)(g:DifferentiableAt ℝ a.symm (a x)):
    Surjective (fderiv ℝ a x):=by
  have right : (a ∘ a.symm)=ᶠ[𝓝 (a x)] id :=
    (a.open_target.eventually_mem (a.map_source atx)).mono fun _ v=>a.right_inv v
  have self : HasFDerivAt a (fderiv ℝ a x) (a.symm (a x)):=by
    rw [a.left_inv atx];exact f.hasFDerivAt
  have both:=self.comp (a x) g.hasFDerivAt
  have unit:HasFDerivAt (a ∘ a.symm) (ContinuousLinearMap.id ℝ Y) (a x):=
    (hasFDerivAt_id (a x)).congr_of_eventuallyEq right
  intro b
  exact ⟨fderiv ℝ a.symm (a x) b,DFunLike.congr_fun (both.unique unit) b⟩

/-- The raw R20 interior supplies its own original written defining sheet.
Use the very same positive material chart in which the original height h
and its points have been read. Differentiability of h is enough: at any such
positive point h is smooth, the genuine physical zero sheet is transverse
to its material time column, and its entire DOC germ (not just its values
on the section) has exactly that same regular defining equation. -/
theorem the_true_open_smooth_interior_of_the_original_degree_one_section_pays_the_actual_regular_material_defining_equation_and_its_smooth_old_height_at_every_positive_source_point
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    (x:E)(h:E→ℝ)(J:OpenPartialHomeomorph (E×ℝ) M)(g:E→H.outside)
    (hd:DifferentiableAt ℝ h x)(gc:ContinuousAt g x)
    (js:(x,h x)∈J.source)
    (forward:ContMDiffAt 𝓘(ℝ,E×ℝ) STModel ∞ J (x,h x))
    (backward:ContMDiffAt STModel 𝓘(ℝ,E×ℝ) ∞ J.symm (J (x,h x)))
    (old:∀ᶠ y in 𝓝 x,g y∈R.sectionSet ∧ J (y,h y)=(g y).val):
    ContDiffAt ℝ ∞ h x ∧ ∃d:E×ℝ→ℝ,ContDiffAt ℝ ∞ d (x,h x) ∧
      d (x,h x)=0 ∧ fderiv ℝ d (x,h x) (0,1)≠0 ∧
      (∀ᶠ u:H.outside in 𝓝 (g x),u∈R.sectionSet ↔ d (J.symm u.val)=0) ∧
      ∀ᶠ q:E×ℝ in 𝓝 (x,h x),d q=0 ↔ q.2=h q.1:=by
  classical
  let z:E×ℝ:=(x,h x)
  let p:=g x
  have fixed:=old.self_of_nhds
  have jz:J z=p.val:=fixed.2
  obtain ⟨m,F,U,V,D,b,dom,tgt,Uo,qU,UF,Fs,Vo,qV,VF,inv,Do,qD,bs,level,germ⟩:=
    (R.interior p fixed.1).1
  let c:=chartAt SpaceTimeModel m
  let a:=J.trans (c.trans F.symm)
  have cs:p.val∈c.source:=by simpa only [c,extChartAt_source] using dom
  have ft:c p.val∈F.target:=tgt
  have atz:z∈a.source:=by
    change z∈J.source ∧ J z∈c.source ∧ c (J z)∈F.target
    rw [jz];exact ⟨js,cs,ft⟩
  have probe:a z=F.symm (c p.val):=by change F.symm (c (J z))=_;rw [jz]
  have pose:F (a z)=c p.val:=by rw [probe]; exact F.right_inv ft
  have inU:a z∈U:=by rw [probe]; exact qU
  have inV:a z∈V:=by rw [probe]; exact qV
  have inD:(a z).2∈D:=by rw [probe]; exact qD
  have valc:c (J z)∈F.target:=by rw [jz]; exact ft
  have csrc:J z∈c.source:=by rw [jz]; exact cs
  have er:ContMDiffAt STModel STModel ∞ c (J z):=
    (contMDiffOn_chart (I:=STModel) (x:=m)).contMDiffAt (c.open_source.mem_nhds csrc)
  have im:F '' V∈𝓝 (c (J z)):=by
    have cont:=F.symm.continuousAt valc
    have vv:F.symm (c (J z))∈V:=inV
    filter_upwards [F.open_target.eventually_mem valc,cont.tendsto.eventually (Vo.eventually_mem vv)] with t ht hv
    exact ⟨F.symm t,hv,F.right_inv ht⟩
  have fs:ContMDiffAt STModel 𝓘(ℝ,ℝ×SpaceModel) ∞ F.symm (c (J z)):=
    contMDiffAt_iff_contDiffAt.mpr (inv.contDiffAt im)
  have sm0:ContMDiffAt 𝓘(ℝ,E×ℝ) 𝓘(ℝ,ℝ×SpaceModel) ∞ (F.symm ∘ (c ∘ J)) z := fs.comp z (er.comp z forward)
  have sm:ContDiffAt ℝ ∞ a z:=by
    change ContDiffAt ℝ ∞ (F.symm ∘ (c ∘ J)) z
    exact contMDiffAt_iff_contDiffAt.mp sm0
  have rev0:ContMDiffAt 𝓘(ℝ,ℝ×SpaceModel) STModel ∞ F (a z):=
    contMDiffAt_iff_contDiffAt.mpr (Fs.contDiffAt (Uo.mem_nhds inU))
  have ct:F (a z)∈c.target:=by rw [pose];exact c.map_source cs
  have rev1:ContMDiffAt STModel STModel ∞ c.symm (F (a z)):=
    (contMDiffOn_chart_symm (I:=STModel) (x:=m)).contMDiffAt (c.open_target.mem_nhds ct)
  have rev2:ContMDiffAt STModel 𝓘(ℝ,E×ℝ) ∞ J.symm (c.symm (F (a z))):=by
    rw [pose,c.left_inv cs,←jz];exact backward
  have inv0:ContMDiffAt 𝓘(ℝ,ℝ×SpaceModel) 𝓘(ℝ,E×ℝ) ∞ (J.symm ∘ (c.symm ∘ F)) (a z) := rev2.comp (a z) (rev1.comp (a z) rev0)
  have inva:ContDiffAt ℝ ∞ a.symm (a z):=by
    change ContDiffAt ℝ ∞ (J.symm ∘ (c.symm ∘ F)) (a z)
    exact contMDiffAt_iff_contDiffAt.mp inv0
  have onto:=written_change_onto a z atz (sm.differentiableAt (by simp)) (inva.differentiableAt (by simp))
  have bsm:ContDiffAt ℝ ∞ b (a z).2:=bs.contDiffAt (Do.mem_nhds inD)
  have eq:∀ᶠ y in 𝓝 x,(a (y,h y)).1=b (a (y,h y)).2:=by
    filter_upwards [old,gc.tendsto.eventually germ] with y hy hr
    change (F.symm (c (J (y,h y)))).1=b (F.symm (c (J (y,h y)))).2
    rw [hy.2];exact hr.mp hy.1
  let d:=fun v:E×ℝ=>(a v).1-b (a v).2
  obtain ⟨vert,smooth⟩:=
    the_actual_positive_material_recut_is_smooth_in_its_own_coordinates_from_the_same_smooth_physical_chart_change_and_the_old_section_graph h x a b hd sm bsm onto eq
  have df:ContDiffAt ℝ ∞ d z:=(contDiffAt_fst.comp z sm).sub (bsm.comp z (contDiffAt_snd.comp z sm))
  have dz:d z=0:=sub_eq_zero.mpr eq.self_of_nhds
  have genuine:∀ᶠ u:H.outside in 𝓝 p,u∈R.sectionSet ↔ d (J.symm u.val)=0:=by
    have inTarget:p.val∈J.target:=jz ▸ J.map_source js
    have nei:∀ᶠ u:H.outside in 𝓝 p,u.val∈J.target:=continuous_subtype_val.continuousAt.tendsto.eventually (J.open_target.eventually_mem inTarget)
    filter_upwards [germ,nei] with u hu room
    change u∈R.sectionSet ↔ (F.symm (c (J (J.symm u.val)))).1-b (F.symm (c (J (J.symm u.val)))).2=0
    rw [J.right_inv room,sub_eq_zero];exact hu
  let S₀:Set (E×ℝ):={q|d q=0}
  obtain ⟨h₁,_,ss,all⟩:=
    EMClassification.a_full_smooth_true_transverse_defining_equation_produces_the_exact_native_generator_time_as_a_smooth_germ_over_the_two_actual_screen_coordinates
      S₀ x (h x) d df dz vert (Eventually.of_forall fun _=>Iff.rfl)
  have graph:ContinuousAt (fun y:E=>(y,h y)) x:=continuousAt_id.prodMk hd.continuousAt
  have same:∀ᶠ y in 𝓝 x,h y=h₁ y:=by
    filter_upwards [eq,graph.tendsto.eventually all] with y hy r
    exact r.mp (sub_eq_zero.mpr hy)
  refine ⟨smooth,d,df,dz,vert,genuine,?_⟩
  have fstc:ContinuousAt (Prod.fst:E×ℝ→E) z:=continuous_fst.continuousAt
  filter_upwards [all,fstc.tendsto.eventually same] with k hk hv
  exact hk.trans (by rw [hv])
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_open_smooth_interior_of_the_original_degree_one_section_pays_the_actual_regular_material_defining_equation_and_its_smooth_old_height_at_every_positive_source_point
