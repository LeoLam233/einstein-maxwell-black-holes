import C30RTod5TheSameCountedDegenerateGaussianAndItsLiteralThreePotentialTracePayAWholeActualAngularTravelCoverBeforeTheLateFillingR2
import C30RTod5TheSameSelectedOriginalExtremeCapBuildsTheFixedAlphaHeightOfItsActualOldOrSharpStationaryGraphWithoutExtraFlightFieldsR3
namespace EMClassification.C30RSeatEnds
open Set Filter Topology Tod4 WedgeEdge ClassificationInput
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

set_option maxHeartbeats 0 in
/-- The already chosen true degenerate Gaussian, not a second cap or a
new horizon trace, supplies both full-time physical transport and the
uniform nonlinear active launch estimates before any filling is built. -/
theorem c30rTod5_the_same_selected_extreme_reader_pays_its_original_full_time_flight_and_a_uniform_measured_nonlinear_switch_cover
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (qa:N.electric=Qe.a)(qb:N.magnetic=Qe.b)(qψ:N.twist=Qe.ψ)
    (R:OriginalC30RSignedDegreeSection H){P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)
    (D:PhysicalReferenceForOneOriginalMark R c)(up:Bool)(T:ℝ)(tp:0<T)(per:∃v>0,∀y∈c.val,P v y=y)
    (ch:ChartedSpace Ω ↥c.val)(u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(n:(z:ℝ×↥c.val)→TVec (V z))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V n 0)
    (cycles:∀z:NativeChain ↥c.val 1,nativeDel1 ↥c.val z=0→∃v:NativeChain ↥c.val 2,nativeDel2 ↥c.val v=z)
    (write:ℝ→↥c.val→M)(tr:↥c.val→ℝ×ℝ×ℝ)
    (lim:∀y,Tendsto (fun s:ℝ=>let z:=write s y;(Qe.a z,Qe.b z,Qe.ψ z)) atTop (𝓝 (tr y))):
    letI:=ch
    let j:=fun (r:ℝ)(z:ℝ×↥c.val)=>(if up then H else H.horizonTimeReverse).actualExpBase (V z,r • n z)
    let σ:=orientedStationaryTime up 1
    ∀(A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H j i)(Γ:↥c.val→ℝ)
      (W:(x:↥c.val)→TangentSpace PC x)(Φ:↥c.val×ℝ→↥c.val),
    OriginalCurrentlyChosenExtremeTravelCapKeepsItsTrueNormalizedChargedReaders R c D j write ch A Γ W Φ →
    (∃η>0,∀r∈Ioo (0:ℝ) η,∀v:ℝ×↥c.val,∀t:ℝ,
      H.flow.eval t (j r v)=j r (v.1+σ*t,D.P.eval (σ*t) v.2)) ∧
    ActualUniformInstalledPowerAndJetOnOneCompactPhysicalAngle (fun k:↥c.val=>chartAt Ω k)
      (fun _=>univ) (fun k=>Metric.ball (chartAt Ω k k) (A k).d)
      (fun _ _ _ _=>True)
      (fun i U δ B=>
        C30RTod5TheActualExtremeLaunchUncutNonlinearFirstJet Qe A Γ Φ D.P.eval up tr i (Icc (1/2:ℝ) 1×ˢU) δ B ∧
        C30RTod5TheActualExtremeLaunchUniformStationaryCompensation A Γ D.P.eval up tr i (Icc (1/2:ℝ) 1×ˢU) δ B):=by
  letI:=ch
  intro j σ A Γ W Φ complete
  obtain ⟨rooms,gs,gp,pde,bal,invP,rad,read,smooth,init,ic,add,inv,gram,perΦ,actual,comm,wr⟩:=complete
  constructor
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,η,ηp,fl⟩:=model
    refine ⟨η,ηp,?_⟩
    intro r hr v t
    have hand:orientedStationaryTime up (σ*t)=t:=by cases up <;> simp [σ,orientedStationaryTime]
    have law: j r (v.1+σ*t,D.P.eval (σ*t) v.2)=H.flow.eval (orientedStationaryTime up (σ*t)) (j r v):=
      (fl r ⟨(neg_lt_zero.mpr ηp).trans hr.1,hr.2⟩ v).2.1 (σ*t)
    exact (by rw [hand] at law;exact law.symm)
  · exact c30rTod5_the_same_counted_extreme_horizon_and_its_actual_three_zero_traces_supply_the_complete_uniform_active_travel_cover_without_any_filling_input
      N Qe qa qb qψ R c up per T tp D ch u V n model cycles A rooms Γ gs gp pde rad W Φ read smooth init ic add inv gram perΦ invP comm actual
      write tr (Eventually.of_forall wr) (by simpa only [qa,qb,qψ] using lim)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod5_the_same_selected_extreme_reader_pays_its_original_full_time_flight_and_a_uniform_measured_nonlinear_switch_cover
