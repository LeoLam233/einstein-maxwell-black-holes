import C30RSeatEndsTheVerySameWhollyAttainedCountedClockWriterAndItsExactPositiveNormalPairReadingsPayThePhysicalBoostAndAllMetricAndFaradayOrdersOnThatSingleSignedTubeR3
import C30RSeatEndsTheUnchangedPhysicalFiniteRindlerChartsHaveTheirTotallyGeodesicZeroSectionsAndANonzeroUniformTimelikeTimeLegInEveryExteriorStationaryTranslateOfTheirActualDeepTubeR2
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology ClassificationInput Tod4 WedgeEdge
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
variable {M S:Type*} [TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S] [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- No new group or angular parameter is chosen: this is the existing
physical stationary flow on the receiving angular body, transported through
the exact label homeomorphism of the wholly attained counting end. -/
theorem the_genuine_wholly_attained_end_itself_has_its_full_positive_normal_flow_law_in_the_receiver_of_its_actual_balanced_writer
 {C K:Type*}[TopologicalSpace C][TopologicalSpace K](H:ClassificationInput (M:=M) (S:=S))
 (mark:C≃ₜK)(P:StationaryFlow C)(pc:Continuous (fun z:ℝ×C=>P.eval z.1 z.2))
 (κ T η:ℝ)(ep:0<η)(period:∀y,P.eval T y=y)
 (G:ℝ→ℝ→C→M)(Y:(ℝ×ℝ)×K→M)
 (physical:∀u v:ℝ,0<u→0<v→Real.sqrt (u*v)<η→∀y:C,G u v y∈H.outside)
 (move:∀ s y u v,G u v y∈H.outside→
  H.flow.eval s (G u v y)=G (Real.exp (κ*s)*u) (Real.exp (-(κ*s))*v) (P.eval s y))
 (eqY:∀u v y,Y ((u,v),mark y)=G u v y):
 let F:=fun z:ℝ×K=>mark (P.eval z.1 (mark.symm z.2))
 Continuous F ∧ (∀m,F (0,m)=m) ∧ (∀m,F (T,m)=m) ∧
 ∀p∈truePositiveNormalSquare η,∀s:ℝ,(Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2)∈truePositiveNormalSquare η→∀m,
  Y ((Real.exp (κ*s)*p.1,Real.exp (-(κ*s))*p.2),F (s,m))=H.flow.eval s (Y (p,m)):=by
 intro F
 refine ⟨mark.continuous.comp (pc.comp (continuous_fst.prodMk (mark.symm.continuous.comp continuous_snd))),?_,?_,?_⟩
 · intro m;change mark (P.eval 0 (mark.symm m))=m;rw [P.zero,mark.apply_symm_apply]
 · intro m;change mark (P.eval T (mark.symm m))=m;rw [period,mark.apply_symm_apply]
 · rintro ⟨u,v⟩ hv s hs m
   let y:=mark.symm m
   have my:mark y=m:=mark.apply_symm_apply m
   have r:Real.sqrt (u*v)<η:=(Real.sqrt_lt' ep).2 (by rw [pow_two];exact mul_lt_mul'' hv.1.2 hv.2.2 hv.1.1.le hv.2.1.le)
   change Y ((Real.exp (κ*s)*u,Real.exp (-(κ*s))*v),mark (P.eval s y))=H.flow.eval s (Y ((u,v),m))
   rw [eqY,←my,eqY];exact (move s y u v (physical _ _ hv.1.1 hv.2.1 r y)).symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_genuine_wholly_attained_end_itself_has_its_full_positive_normal_flow_law_in_the_receiver_of_its_actual_balanced_writer
