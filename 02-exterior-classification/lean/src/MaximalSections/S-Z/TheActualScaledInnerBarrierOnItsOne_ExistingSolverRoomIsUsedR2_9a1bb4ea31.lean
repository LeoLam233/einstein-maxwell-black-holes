import C30RTod5TheActualActiveOrUnmodifiedScaledPowerCurvaturesReturnToTheVerySameRoundedOldProfileInBothOriginalOrientationsWithItsActualIndependentMetricWeight
import C30RTod5TheActualSolvedFillingReceivesTheSamePhysicalBarrierPressureAndCurvatureInItsOwnNativeChartFromAnyTrueTerminalOrOriginalRoomR2

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix
open Tod3.SpinClifford Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false
variable {K I J:Type*}[TopologicalSpace K]{d:K→ℝ}

set_option maxHeartbeats 0 in
/-- A normalized receiving frame is used only to evaluate the same
old even profile in its true signed collar. Both comparisons
transport to the physical solver's original chart with its actual
time-preserving covariance. -/
theorem c30rTod5_the_actual_scaled_power_receipt_of_one_physical_inner_end_gives_the_same_even_graph_both_strict_signs_in_each_original_solver_room
    (C:ActualPhysicalDoubleChartCover d I SpaceModel)(S:Set ℝ)
    (W:ActualSignedGenuineSharpPhysicalPieces (J:=J) C S)(one:(1:ℝ)∈S)
    (x:ActualFillingDouble d)(i j:I)(xi:x∈(C.chart i).source)(xj:x∈(C.chart j).source)
    (Z:Cov2)(F:SpaceTimeModel→SpaceTimeModel)(z:SpaceTimeModel)
    (U:ActualFillingDouble d→ℝ)(r:SpaceTimeModel→ℝ)(h:ℝ→ℝ)
    (ε m ρ lo hi A k p σ t:ℝ)(ep:0<ε)(mp:0<m)(rp:0<z 1)
    (sig:σ=1 ∨ σ=-1)(extreme:Bool)
    (D:Set SpaceTimeModel)(E:Set SpaceModel)(Do:IsOpen D)(Eo:IsOpen E)
    (zD:z∈D)(Ey:C.chart i x∈E)
    (fc:ContDiffOn ℝ ∞ F D)(ju:IsUnit (actualChartJacobian F z).det)
    (Fz:F z=actualAxisRepack.symm (0,C.chart i x))
    (hc:ContDiffOn ℝ 2 (U∘(C.chart i).symm) E)
    (rC:ContinuousAt (r∘F) z)(rvalid:r (F z)-ρ∈Ioo lo hi):
    let PS:SpaceTimeModel→L[ℝ]SpaceModel:=(ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp actualAxisRepack.toContinuousLinearMap
    let G(i:I):Cov2:=fun w=>W.actualTensor 1 i (PS w)
    let U'(i:I):SpaceModel→ℝ:=U∘(C.chart i).symm
    let a:=fun b:Bool=>if b then (1:ℝ) else -1
    let power:=if extreme then -p else p
    let q:=if extreme then k else -k
    let c:=if extreme then ε*σ else σ
    let ζ:=if extreme then ε^(1-p) else ε^p
    let sl:=fun b w (i:Ix3)=>if i=0 then
      (if extreme then c30rTod5DegenerateScaledPowerSlope k p (a b*ζ) (w 1)
       else c30rTod5ActualNondegenerateScaledPowerSlope k p (a b*ζ) (w 1)) else 0
    (Z=ᶠ[𝓝 z] fun w=>(m⁻¹^2) •
      ((actualChartJacobian F w).transpose*G i (F w)*actualChartJacobian F w))→
    EqOn h (fun y=>A+q*(ρ+y)^power) (Ioo lo hi)→
    (∀ᶠ w in 𝓝 z,c*(F w) 0=w 0+t ∧ r (F w)=ε*w 1 ∧
      U' i (PS (F w))=h (r (F w)-ρ))→
    (∀b,0<stationaryGraphPressure Z (sl b) z)→
    chartVectorDivergence Z (stationaryGraphNormalCoord Z (sl true)) z<0→
    0<chartVectorDivergence Z (stationaryGraphNormalCoord Z (sl false)) z→
    let w:=actualAxisRepack.symm (0,C.chart j x)
    let p (a:ℝ):GraphSlopeField:=c30rHeightSlope ((fun y:ActualFillingDouble d=>a*U y)∘(C.chart j).symm)
    (∃V:Set SpaceModel,IsOpen V ∧ C.chart j x∈V ∧ ContDiffOn ℝ 2 (U' j) V) ∧
    0<stationaryGraphPressure (G j) (p 1) w ∧ 0<stationaryGraphPressure (G j) (p (-1)) w ∧
    chartVectorDivergence (G j) (stationaryGraphNormalCoord (G j) (p 1)) w<0 ∧
    0<chartVectorDivergence (G j) (stationaryGraphNormalCoord (G j) (p (-1))) w:=by
  intro PS G U' a power q c ζ sl read eqH eqR press low high w p'
  let O:=PS⁻¹'(C.chart i).target
  have Oo:IsOpen O:=(C.chart i).open_target.preimage PS.continuous
  have atY:PS (F z)=C.chart i x:=by
    rw [Fz]
    change (actualAxisRepack (actualAxisRepack.symm (0,C.chart i x))).2=_
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have target:F z∈O:=by change PS (F z)∈(C.chart i).target;rw [atY];exact (C.chart i).map_source xi
  have gS(m n:Ix4):ContDiffOn ℝ ∞ (fun w=>G i w m n) O:=
    (W.glued_joint_within i m n).comp (contDiff_const.prodMk PS.contDiff).contDiffOn (fun _ h=>⟨one,h⟩)
  have gSign(y:SpaceTimeModel)(hy:y∈O):=(W.physical_sign_and_frame one (i:=i) hy)
  have curved:=(c30rTod5_the_same_old_even_barrier_in_a_true_scaled_active_or_raw_receiving_germ_gets_both_original_strict_curvatures_with_its_independent_physical_metric_weight
      (G i) Z F z (U' i) h r ε m ρ lo hi A k p σ t ep mp rp sig extreme O D Oo Do zD target fc gS
      (fun y hy=>(gSign y hy).2.1) (fun y hy=>(gSign y hy).1) ju E Eo (by change PS (F z)∈E;rw [atY];exact Ey) hc
      read rC rvalid eqH eqR press low high)
  rw [Fz] at curved
  let T:=C.trueTransition j i
  let V:=C.trueTransitionDomain j i ∩ T ⁻¹' E
  have Vo:IsOpen V:=(C.true_transition_smooth j i).continuousOn.isOpen_inter_preimage (C.true_transition_domain_open j i) Eo
  have zV:C.chart j x∈V:=⟨(C.true_transition_reads_the_same_point j i x xj xi).1,
    by change T (C.chart j x)∈E;rw [show T (C.chart j x)=C.chart i x from
      (C.true_transition_reads_the_same_point j i x xj xi).2];exact Ey⟩
  have cj:ContDiffOn ℝ 2 (U' j) V:=by
    have ts:ContDiffOn ℝ 2 T V:=((C.true_transition_smooth j i).of_le (by simp)).mono inter_subset_left
    refine (hc.comp ts (fun w hw=>hw.2)).congr ?_
    intro w hw
    change U ((C.chart j).symm w)=U ((C.chart i).symm ((C.chart i) ((C.chart j).symm w)))
    rw [(C.chart i).left_inv (show (C.chart j).symm w∈(C.chart i).source from hw.1.2)]
  have changeRoom (b:Bool)
      (pos:0<stationaryGraphPressure (G i) (c30rHeightSlope (fun y=>a b*U' i y))
        (actualAxisRepack.symm (0,C.chart i x))):=
    c30rTod5_the_same_barrier_height_in_another_true_installed_chart_gives_the_actual_solver_all_of_its_pressure_and_curvature
      C S W 1 one i j x xi xj (fun y=>a b*U y) E V Eo Vo Ey zV
      (contDiffOn_const.mul hc) (contDiffOn_const.mul cj) pos
  obtain ⟨pP,pL⟩:=changeRoom true curved.1
  obtain ⟨qP,qL⟩:=changeRoom false curved.2.1
  exact ⟨⟨V,Vo,zV,cj⟩,pP,qP,pL ▸ curved.2.2.1,qL ▸ curved.2.2.2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_scaled_power_receipt_of_one_physical_inner_end_gives_the_same_even_graph_both_strict_signs_in_each_original_solver_room
