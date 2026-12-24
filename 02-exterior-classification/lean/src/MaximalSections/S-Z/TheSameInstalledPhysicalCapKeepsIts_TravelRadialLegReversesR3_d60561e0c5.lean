import C30RTod5TheActualThreeInstalledCapMetricsHaveTheSameLeadingNormalizedTimeRadiusAndScreenColumnsUsedForTheirPhysicalSwitchesR2
import C30RTod5TheTimeOneTravelPhaseAndBothPhysicalScaleColumnsMakeOneExactInvertibleNativeSwitchFrameR2

namespace EMClassification.Tod4
open Set Function Matrix ContinuousLinearMap
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S T I:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}[Fintype I]
  {K:Set (C30RBase H)}{d:K→ℝ}{A:ActualFillingOriginalInteriorAndTerminalCharts d (C30RBase H) T Ω}
  {L:(ℝ×Ω)≃L[ℝ]SpaceModel}{R:C30RTod5ActualSameTruncationShellRoster A L I}{S₀:Set ℝ}

/-- Normalized basis entries of the actual cap. The original gamma
and angular screen are not changed by reversing the doubled radial
leg. Its sign is necessary in the real switched derivative. -/
theorem c30rTod5_the_exact_same_true_cap_has_one_normalized_matrix_on_either_signed_radial_copy
    (P:C30RTod5OriginalAngularCapSeed R S₀)(j:T)(s₁:(1:ℝ)∈S₀)(y:SpaceModel)
    (ys:y∈((A.closedWrittenDoubleCover.repackNative L).chart (.inr j)).target)
    (xp:0<c30rTod5ActualRoundedRadiusOfExistingCap P j y)(sgn:ℝ)(sign:sgn^2=1):
    let C:=P.producesIntrinsicCaps
    let i:=R.label j
    let x:=c30rTod5ActualRoundedRadiusOfExistingCap P j y
    let z:=((1:ℝ),(L.symm y).2)
    let a:=match P.kind i with
      | .asymptoticallyFlat=>(P.timeUnits i)⁻¹
      | _=>(P.timeUnits i*x)⁻¹
    let b:=match P.kind i with
      | .degenerate=>P.gapUnits i*x
      | _=>P.gapUnits i
    let c:=match P.kind i with
      | .asymptoticallyFlat=>x⁻¹
      | _=>(1:ℝ)
    ∃ (ha:a≠0)(hb:sgn*b≠0)(hc:c≠0),
      let J:=c30rTod5PhysicalCapTravelFrame L a (sgn*b) c ha hb hc (C.drift j (1,y))
      let B:=actualChartJacobian J (0:SpaceTimeModel)
      let γ:=P.γ j z
      let u:=match P.kind i with
        | .asymptoticallyFlat=>(1:ℝ)
        | .nondegenerate=>P.Γ j z*(P.κ i)^2
        | .degenerate=>P.Γ j z
      let v:=match P.kind i with
        | .asymptoticallyFlat=>(1:ℝ)
        | _=>P.Γ j z
      B.transpose*C.writtenModel j 1 y*B=
        !![-u,0,0,0;0,v,0,0;0,0,γ (1,0) (1,0),γ (0,1) (1,0);0,0,γ (1,0) (0,1),γ (0,1) (0,1)] :=by
  intro C i x z a b c
  have sn:sgn≠0:=by intro eq;rw [eq] at sign; norm_num at sign
  have an:a≠0:=by
    dsimp only [a]
    split
    · exact inv_ne_zero (P.timeUnitsPos i).ne'
    · exact inv_ne_zero (mul_ne_zero (P.timeUnitsPos i).ne' xp.ne')
  have bn:b≠0:=by
    dsimp only [b]
    split
    · exact mul_ne_zero (P.gapUnitsPos i).ne' xp.ne'
    · exact (P.gapUnitsPos i).ne'
  have cn:c≠0:=by
    dsimp only [c]
    split
    · exact inv_ne_zero xp.ne'
    · exact one_ne_zero
  let br:=mul_ne_zero sn bn
  refine ⟨an,br,cn,?_⟩
  intro J B γ u v
  let frame(w:E):ℝ×ℝ×Ω:=(w 0,sgn*w 1,(w 2,w 3))
  let view(q:ℝ×ℝ×Ω):E:=actualAxisRepack.symm
    (a*q.1,L (b*q.2.1,c • q.2.2-(a*q.1) • C.drift j (1,y)))
  have col(w:E):J w=view (frame w):=by
    change _=actualAxisRepack.symm
      (a*w 0,L (b*(sgn*w 1),c • (w 2,w 3)-(a*w 0) • C.drift j (1,y)))
    rw [show J w=actualAxisRepack.symm
      (a*w 0,L ((sgn*b)*w 1,c • (w 2,w 3)-(a*w 0) • C.drift j (1,y))) from
      c30rTod5_actual_physical_compensated_frame_reads_the_four_literal_native_columns
        L a (sgn*b) c an br cn (C.drift j (1,y)) w]
    rw [mul_comm sgn b,mul_assoc b sgn]
  have read₀:=c30rTod5_the_same_generated_cap_has_the_exact_compensated_travel_gram_in_each_of_its_three_native_physical_frames
    P j s₁ y ys xp
  have Q(w q:E):actualFillingPair4 (C.writtenModel j 1 y) (J w) (J q)=
      -u*(w 0)*(q 0)+v*(w 1)*(q 1)+γ (w 2,w 3) (q 2,q 3):=by
    rw [col,col]
    have mult:v*(sgn*w 1)*(sgn*q 1)=v*(w 1)*(q 1):=by
      calc
        _=sgn^2*(v*(w 1)*(q 1)):=by ring
        _=_:=by rw [sign,one_mul]
    have calc₀:=read₀ (frame w) (frame q)
    change actualFillingPair4 (C.writtenModel j 1 y) (view (frame w)) (view (frame q))=_ at calc₀
    cases kk:P.kind (R.label j) <;>
      simp only [u,v,γ,z,i,frame,kk] at calc₀ ⊢ <;> rw [calc₀]
    · linear_combination (w 1*q 1)*sign
    · linear_combination (P.Γ j z*(w 1)*(q 1))*sign
    · linear_combination (P.Γ j z*(w 1)*(q 1))*sign
  have law:∀w q:E,actualFillingPair4 (B.transpose*C.writtenModel j 1 y*B) w q=
      actualFillingPair4 (C.writtenModel j 1 y) (J w) (J q):=
    fun w q=>(c30rTod5_the_physical_travel_frame_supplies_invertibility_and_no_spatial_input_in_the_original_time_row
      L a (sgn*b) c an br cn (C.drift j (1,y))).2.2.2 w q (C.writtenModel j 1 y)
  ext k m
  rw [←c30rTod5_true_written_pair_on_basis_columns (B.transpose*C.writtenModel j 1 y*B) k m,law,Q]
  fin_cases k <;> fin_cases m <;>
    simp [eAxis,show ((0,0):Ω)=0 from rfl,map_zero,_root_.zero_apply]
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_exact_same_true_cap_has_one_normalized_matrix_on_either_signed_radial_copy
