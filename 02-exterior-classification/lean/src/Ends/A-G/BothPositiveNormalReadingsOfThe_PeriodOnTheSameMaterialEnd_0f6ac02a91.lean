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

/-- A balanced all-time material writer determines the full angular action
on the positive square, including arbitrarily small nonperiod times. No
point on either axis or at a virtual corner is used. -/
theorem the_true_all_time_readers_of_the_same_balanced_original_end_own_the_whole_two_normal_flow_law_in_its_positive_square
 {C:Type*}[TopologicalSpace C](H:ClassificationInput (M:=M) (S:=S))(P:StationaryFlow C)
 (κ d:ℝ)(G:(ℝ×ℝ)×C→M)(X:ℝ→ℝ→C→M)(kp:0<κ)
 (pos:∀u v:ℝ,(u,v)∈truePositiveNormalSquare d→∀y,X u v y=G ((u,v),y))
 (flow:∀r>0,∀s y,X (r*Real.exp (κ*s)) (r*Real.exp (-(κ*s))) y=H.flow.eval s (G ((r,r),P.eval (-s) y))) :
 ∀p∈truePositiveNormalSquare d,∀t:ℝ,(Real.exp (κ*t)*p.1,Real.exp (-(κ*t))*p.2)∈truePositiveNormalSquare d→∀y,
  G ((Real.exp (κ*t)*p.1,Real.exp (-(κ*t))*p.2),P.eval t y)=H.flow.eval t (G (p,y)):=by
   intro p h t ht y
   let r:=Real.sqrt (p.1*p.2)
   let s:=Real.log (p.1/r)/κ
   have rp:0<r:=Real.sqrt_pos.2 (mul_pos h.1.1 h.2.1)
   have sq:r^2=p.1*p.2:=Real.sq_sqrt (mul_pos h.1.1 h.2.1).le
   have ks:κ*s=Real.log (p.1/r):=by dsimp only [s];field_simp [kp.ne']
   have es:Real.exp (κ*s)=p.1/r:=by rw [ks,Real.exp_log (div_pos h.1.1 rp)]
   have e₁:r*Real.exp (κ*s)=p.1:=by rw [es];field_simp [rp.ne']
   have e₂:r*Real.exp (-(κ*s))=p.2:=by
     rw [Real.exp_neg,es,inv_div]
     field_simp [h.1.1.ne']
     nlinarith only [sq]
   have e₃:r*Real.exp (κ*(t+s))=Real.exp (κ*t)*p.1:=by rw [mul_add,Real.exp_add,←e₁];ring
   have e₄:r*Real.exp (-(κ*(t+s)))=Real.exp (-(κ*t))*p.2:=by rw [mul_add,neg_add,Real.exp_add,←e₂];ring
   have marker:P.eval (-(t+s)) (P.eval t y)=P.eval (-s) y:=by
     rw [←P.add,show -(t+s)+t= -s by ring]
   have xs:=flow r rp s y;rw [e₁,e₂] at xs
   have xt:=flow r rp (t+s) (P.eval t y);rw [e₃,e₄,marker] at xt
   calc
     _=X (Real.exp (κ*t)*p.1) (Real.exp (-(κ*t))*p.2) (P.eval t y):=(pos _ _ ht _).symm
     _=H.flow.eval (t+s) (G ((r,r),P.eval (-s) y)):=xt
     _=H.flow.eval t (X p.1 p.2 y):=by rw [xs,H.flow.add]
     _=H.flow.eval t (G (p,y)):=congrArg _ (pos _ _ h y)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_all_time_readers_of_the_same_balanced_original_end_own_the_whole_two_normal_flow_law_in_its_positive_square
