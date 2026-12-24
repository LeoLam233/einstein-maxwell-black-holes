import C30RSeatEndsTheTrueOpenSmoothInteriorOfTheOriginalR20SectionPaysItsRegularZeroEquationAndTheActualOldHeightIsSmoothInItsSamePositiveMaterialSpacetimeRoomR3
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
variable {E X Z:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
 [TopologicalSpace Z][TopologicalSpace X][ChartedSpace Z X]
/-- In the entered native angular/radial chart the intrinsic C¹ height is the
same h that appears in the physical graph, even if the recut angle has a critical
point. One uses only the invertibility of the *four-dimensional* material map. -/
theorem the_native_differentiable_height_of_the_true_old_section_is_smooth_in_the_same_physical_material_chart_and_its_actual_written_graph_keeps_its_regular_defining_germ
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (I:ModelWithCorners ℝ E Z)(e:OpenPartialHomeomorph X E)(x:X)(ex:x∈e.source)
 (ef:ContMDiffAt I 𝓘(ℝ,E) ∞ e x)(eb:ContMDiffAt 𝓘(ℝ,E) I ∞ e.symm (e x))
 (h:X→ℝ)(g:X→H.outside)(F:OpenPartialHomeomorph (X×ℝ) M)
 (hd:ContMDiffAt I RModel 1 h x)(gc:ContinuousAt g x)(inside:(x,h x)∈F.source)
 (fs:ContMDiffAt (I.prod RModel) STModel ∞ F (x,h x))
 (bs:ContMDiffAt STModel (I.prod RModel) ∞ F.symm (F (x,h x)))
 (germ:∀ᶠ y in 𝓝 x,g y∈R.sectionSet ∧ F (y,h y)=(g y).val):
 let h':=h∘e.symm
 let J:OpenPartialHomeomorph (E×ℝ) M:=(e.symm.prod (OpenPartialHomeomorph.refl ℝ)).trans F
 ContMDiffAt I RModel ∞ h x ∧ ContDiffAt ℝ ∞ h' (e x) ∧
 ∃d:E×ℝ→ℝ,ContDiffAt ℝ ∞ d (e x,h' (e x)) ∧ d (e x,h' (e x))=0 ∧
   fderiv ℝ d (e x,h' (e x)) (0,1)≠0 ∧
   (∀ᶠ u:H.outside in 𝓝 (g x),u∈R.sectionSet ↔ d (J.symm u.val)=0) ∧
   ∀ᶠ z:E×ℝ in 𝓝 (e x,h' (e x)),d z=0 ↔ z.2=h' z.1:=by
  intro h' J
  let C:=e.symm.prod (OpenPartialHomeomorph.refl ℝ)
  let z:=(e x,h' (e x))
  have center:e.symm (e x)=x:=e.left_inv ex
  have hz:h' (e x)=h x:=congrArg h center
  have forward:C z=(x,h x):=Prod.ext center hz
  have jc:J z=F (x,h x):=congrArg F forward
  have bought:z∈C.source:=⟨e.map_source ex,mem_univ _⟩
  have jsrc:z∈J.source:=by
    refine ⟨bought,?_⟩
    change C z ∈ F.source
    rw [forward];exact inside
  have first:ContMDiffAt 𝓘(ℝ,E×ℝ) 𝓘(ℝ,E) ∞ Prod.fst z:=contMDiffAt_iff_contDiffAt.mpr contDiff_fst.contDiffAt
  have second:ContMDiffAt 𝓘(ℝ,E×ℝ) RModel ∞ Prod.snd z:=contMDiffAt_iff_contDiffAt.mpr contDiff_snd.contDiffAt
  have cs:ContMDiffAt 𝓘(ℝ,E×ℝ) (I.prod RModel) ∞ C z:=(eb.comp z first).prodMk second
  have cr:ContMDiffAt (I.prod RModel) 𝓘(ℝ,E×ℝ) ∞ C.symm (x,h x):=
    (ef.comp (x,h x) contMDiffAt_fst).prodMk_space contMDiffAt_snd
  have f':ContMDiffAt 𝓘(ℝ,E×ℝ) STModel ∞ J z:=
    (show ContMDiffAt (I.prod RModel) STModel ∞ F (C z) from forward.symm ▸ fs).comp z cs
  have ret:F.symm (J z)=(x,h x):=jc ▸ F.left_inv inside
  have b':ContMDiffAt STModel 𝓘(ℝ,E×ℝ) ∞ J.symm (J z):=
    (show ContMDiffAt (I.prod RModel) 𝓘(ℝ,E×ℝ) ∞ C.symm (F.symm (J z)) from ret.symm ▸ cr).comp (J z) (jc.symm ▸ bs)
  have dh:DifferentiableAt ℝ h' (e x):=
    (contMDiffAt_iff_contDiffAt.mp ((show ContMDiffAt I RModel 1 h (e.symm (e x)) from center.symm ▸ hd).comp (e x) (eb.of_le (by simp)))).differentiableAt (by simp)
  have ce:Tendsto e.symm (𝓝 (e x)) (𝓝 x):=by simpa only [center] using eb.continuousAt.tendsto
  have gg:ContinuousAt (g∘e.symm) (e x):=(show ContinuousAt g (e.symm (e x)) from center.symm ▸ gc).comp eb.continuousAt
  have here:∀ᶠ y in 𝓝 (e x),(g∘e.symm) y∈R.sectionSet ∧ J (y,h' y)=((g∘e.symm) y).val:=ce.eventually germ
  obtain ⟨smooth,d,dsm,dz,trans,genuine,written⟩:=
    the_true_open_smooth_interior_of_the_original_degree_one_section_pays_the_actual_regular_material_defining_equation_and_its_smooth_old_height_at_every_positive_source_point R (e x) h' J (g∘e.symm) dh gg jsrc f' b' here
  have hs:ContMDiffAt 𝓘(ℝ,E) RModel ∞ h' (e x):=contMDiffAt_iff_contDiffAt.mpr smooth
  have eq:h=ᶠ[𝓝 x] h'∘e:=(e.open_source.eventually_mem ex).mono (fun y hy=>(congrArg h (e.left_inv hy)).symm)
  refine ⟨(hs.comp x ef).congr_of_eventuallyEq eq,smooth,d,dsm,dz,trans,?_,written⟩
  simpa only [Function.comp_apply,center] using genuine
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_native_differentiable_height_of_the_true_old_section_is_smooth_in_the_same_physical_material_chart_and_its_actual_written_graph_keeps_its_regular_defining_germ
