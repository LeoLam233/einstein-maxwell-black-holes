import C30RSeatEndsTheEnteredRegularMaterialGraphOfTheOneOriginalDegreeSectionGivesItsOwnOpenInverseInItsPositiveBranchCoordinatesWithoutAssumingASectionChartR2
import C30RSeatEndsTheSamePositiveProductRootHasItsTrueLogarithmicVelocity
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]

private theorem actual_continuous_root_at_transverse_positive_time
 (F:E×ℝ→ℝ)(h:E→ℝ)(x:E)(hc:ContinuousAt h x)(fs:ContDiffAt ℝ 1 F (x,h x))
 (nz:fderiv ℝ F (x,h x) (0,1)≠0)(locus:∀ᶠ y in 𝓝 x,F (y,h y)=0):ContDiffAt ℝ 1 h x:=by
 let z:=(x,h x);let m:=fderiv ℝ F z (0,1)
 let L:=m • ContinuousLinearMap.id ℝ ℝ;let Inv:=m⁻¹ • ContinuousLinearMap.id ℝ ℝ
 have pos:m≠0:=nz
 let I:ℝ≃L[ℝ]ℝ:=ContinuousLinearEquiv.equivOfInverse L Inv
   (fun t=>by change m⁻¹*(m*t)=t;field_simp [pos]) (fun t=>by change m*(m⁻¹*t)=t;field_simp [pos])
 have col:(fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ E ℝ)=L:=by
   apply ContinuousLinearMap.ext
   intro t
   change fderiv ℝ F z (0,t)=m*t
   rw [show ((0,t):E×ℝ)=t • ((0,1):E×ℝ) by simp,map_smul,smul_eq_mul];exact mul_comm _ _
 have iv:((fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ E ℝ)).IsInvertible:=by rw [col]; exact ⟨I,rfl⟩
 let k:=fs.implicitFunction (by decide) iv
 have smooth:ContDiffAt ℝ 1 k x:=fs.contDiffAt_implicitFunction _ _
 have eq:∀ᶠ p in 𝓝 z,F p=F z ↔ k p.1=p.2:=fs.eventually_apply_eq_iff_implicitFunction _ _
 have toGraph:Tendsto (fun y:E=>(y,h y)) (𝓝 x) (𝓝 z):=continuousAt_id.prodMk hc
 have fixed:F z=0:=locus.self_of_nhds
 exact smooth.congr_of_eventuallyEq ((locus.and (toGraph.eventually eq)).mono
   (fun y hy=>(hy.2.mp (hy.1.trans fixed.symm)).symm))

/-- No differentiability of the already selected old height, or boundedness
towards the indicated end, is assumed. Its true positive-time line is timelike
in one of the two orientations at the represented event. The cooriented old
zero sheet supplies the nonvanishing derivative of its actual scalar equation. -/
theorem the_continuous_marked_recrossing_height_of_the_genuine_original_section_in_its_true_positive_normal_tube_is_smooth_from_the_physical_time_column_without_any_axis_bound
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (x:E)(h:E→ℝ)(G:E→R.sectionSet)(J:OpenPartialHomeomorph (E×ℝ) M)
 (hc:ContinuousAt h x)(js:(x,h x)∈J.source)
 (fw:ContMDiffAt 𝓘(ℝ,E×ℝ) STModel ∞ J (x,h x))
 (bk:ContMDiffAt STModel 𝓘(ℝ,E×ℝ) ∞ J.symm (J (x,h x)))
 (graph:∀ᶠ y in 𝓝 x,J (y,h y)=(G y).val.val)
 (sign:let p:=J (x,h x);let n:=mfderiv 𝓘(ℝ,E×ℝ) STModel J (x,h x) (0,1)
   FutureCausal H.g H.timeDirection p n ∨ FutureCausal H.g H.timeDirection p (-n)):
 ContDiffAt ℝ ∞ h x ∧ ∃c:OpenPartialHomeomorph R.sectionSet E,G x∈c.source ∧ x∈c.target ∧
    c (G x)=x ∧ (c:R.sectionSet→E)=(fun p=>(J.symm p.val.val).1) ∧ (c.symm:E→R.sectionSet)=G:=by
 classical
 let z:=(x,h x);let p:=(G x).val;let I:=𝓘(ℝ,E×ℝ)
 let n:=mfderiv I STModel J z (0,1)
 have hit:J z=p.val:=graph.self_of_nhds
 obtain ⟨O,d,op,pO,smooth,positive,level⟩:=(R.interior p (G x).property).2
 have sO:J z∈O:=hit.symm ▸ pO
 have ds:ContMDiffAt STModel RModel 1 d (J z):=smooth.contMDiffAt (op.mem_nhds sO)
 let F:E×ℝ→ℝ:=d∘J
 have fs:ContDiffAt ℝ 1 F z:=contMDiffAt_iff_contDiffAt.mp (ds.comp z (fw.of_le (by simp)))
 have causal:mfderiv STModel RModel d (J z) n≠0:=by
   rcases sign with fut|past
   · exact (positive _ sO n fut).ne'
   · have g:=positive _ sO (-n) past
     rw [map_neg] at g
     exact (neg_pos.mp g).ne
 have v:fderiv ℝ F z (0,1)=mfderiv STModel RModel d (J z) n:=by
   rw [←mfderiv_eq_fderiv]
   exact mfderiv_comp_apply (I:=I) (I':=STModel) (I'':=RModel) (g:=d) (f:=(J:E×ℝ→M))
     z (ds.mdifferentiableAt (by simp)) (fw.mdifferentiableAt (by simp)) ((0,1):E×ℝ)
 have cg:ContinuousAt (fun w:E=>(G w).val.val) x:=by
   have jc:ContinuousAt (fun w:E=>J (w,h w)) x:=
      ContinuousAt.comp (f:=fun w:E=>(w,h w)) (g:=(J:E×ℝ→M)) (x:=x) fw.continuousAt (continuousAt_id.prodMk hc)
   exact jc.congr_of_eventuallyEq (graph.mono (fun _ e=>e.symm))
 have gp:ContinuousAt (fun w:E=>(G w).val) x:=Topology.IsInducing.subtypeVal.continuousAt_iff.mpr cg
 have zero:∀ᶠ w in 𝓝 x,F (w,h w)=0:=by
   filter_upwards [graph,gp.tendsto.eventually level] with w eq l
   change d (J (w,h w))=0;rw [eq];exact l.mp (G w).property
 have old:=actual_continuous_root_at_transverse_positive_time F h x hc fs (v.symm ▸ causal) zero
 exact the_genuine_regular_positive_material_graph_produces_its_actual_old_section_coordinate_with_the_given_material_writer_as_its_literal_inverse R x h G J (old.differentiableAt (by decide)) js fw bk graph
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_continuous_marked_recrossing_height_of_the_genuine_original_section_in_its_true_positive_normal_tube_is_smooth_from_the_physical_time_column_without_any_axis_bound
