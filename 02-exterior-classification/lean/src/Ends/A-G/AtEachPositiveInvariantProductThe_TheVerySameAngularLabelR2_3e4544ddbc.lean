import C30RSeatEndsAtEveryFiniteMarkOfTheVerySamePeriodicGaussianArmTheFixedOriginalNormalExponentialAndOneTrueReturnProduceASmoothProductRadiusCutRootAtAnArbitrarilySmallPositiveAxisWithItsExactPhysicalEventR2
import C30RSeatEndsTheVerySameNamedSignedArmOfTheMarkedOriginalComponentOwnsItsActualSmoothStationaryScaleAndAllItsPhysicalFlightsWithoutAnyFurtherCovarianceHypothesisR3
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput WedgeEdge GeodesicPath
noncomputable section
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
theorem the_positive_finite_axis_product_event_is_the_literal_original_stationary_translate_of_the_same_normal_exponential_reader_after_each_actual_integer_time_period
    (H:ClassificationInput (M:=M) (S:=S))(J:ℝ→ℝ×C→M)(κ T S₀:ℝ)(y:C)
    (D:ActualNativeGaussianFermiWriter H J κ T y)
    (step:∀r t (i:C),J r (t,i)∈H.outside→J r (t+T,i)=H.flow.eval S₀ (J r (t,i)))
    (n:ℕ)(w:(ℝ×Ω)×ℝ)
    (inRoom:materialFiniteNormalPoint w.2 (w.1.1/w.2) w.1.2∈D.U)(ap:0<w.2)(rad:0<w.1.1):
    let p:=materialFiniteNormalPoint w.2 (w.1.1/w.2) w.1.2
    let q:=actualArmSpacetimeRead J κ y (D.e p)
    q∈H.outside ∧ actualPeriodLiftedFiniteProductEvent J κ ((n:ℝ)*T) y D.e w=H.flow.eval ((n:ℝ)*S₀) q ∧
      actualPeriodLiftedFiniteProductEvent J κ ((n:ℝ)*T) y D.e w∈H.outside:=by
  intro p q
  obtain ⟨pa,pb,_⟩:=materialFiniteNormalPoint_reads w.2 (w.1.1/w.2) w.1.2
  have original:q∈H.outside:=((D.properties p inRoom).2.2 (pa.symm ▸ ap) (pb.symm ▸ div_pos rad ap)).2.1
  let v:=D.e p
  let rt:=κ*v 0*v 1/2
  let tm:=Real.log (v 0)/κ
  let i:=(chartAt Ω y).symm (v 2,v 3)
  have id(n:ℕ):J rt (tm+(n:ℝ)*T,i)=H.flow.eval ((n:ℝ)*S₀) q:=by
    induction n with
    | zero=>rw [Nat.cast_zero,zero_mul,zero_mul,add_zero,H.flow.zero];rfl
    | succ n ih=>
      have old:J rt (tm+(n:ℝ)*T,i)∈H.outside:=ih.symm ▸ H.outside_stationary _ original
      have shift:=step rt (tm+(n:ℝ)*T) i old
      have time:tm+(↑(n+1):ℝ)*T=(tm+(n:ℝ)*T)+T:=by push_cast;ring
      have flow:(↑(n+1):ℝ)*S₀=S₀+(n:ℝ)*S₀:=by push_cast;ring
      rw [time,shift,ih,flow,H.flow.add]
  have eq:=id n
  have e : actualPeriodLiftedFiniteProductEvent J κ ((n:ℝ)*T) y D.e w=H.flow.eval ((n:ℝ)*S₀) q := eq
  exact ⟨original,e,e.symm ▸ H.outside_stationary _ original⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_positive_finite_axis_product_event_is_the_literal_original_stationary_translate_of_the_same_normal_exponential_reader_after_each_actual_integer_time_period
