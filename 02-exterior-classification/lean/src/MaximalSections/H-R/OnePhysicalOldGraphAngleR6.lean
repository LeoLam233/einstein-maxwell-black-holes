import C30RTod5ActualCompactClockReserveR2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_C2_REGISTERED_PRESSURE_COVARIANCE_R4

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Matrix BigOperators
noncomputable section

variable {B : Type*} [TopologicalSpace B]

private theorem actualFilling_stationary_block_transpose_keeps_its_literal_clock
    (J : Matrix Ix3 Ix3 ℝ) :
    (actualFillingStationaryBlock J).transpose.mulVec actualFillingADMTimeCovector=actualFillingADMTimeCovector := by
  funext i
  change (∑ j : Ix4,(actualFillingStationaryBlock J) j i*actualFillingADMTimeCovector j)=_
  rw [Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun k=>?_) i <;>
    simp [actualFillingStationaryBlock,actualFillingADMTimeCovector]

private theorem c30rTod5_same_signed_metric_preserves_the_mixed_two_original_conormals
    (T K Q : Matrix Ix4 Ix4 ℝ) (a b : Ix4→ℝ) (tk : T*K=1) :
    let a' := T.transpose.mulVec a
    let b' := T.transpose.mulVec b
    a' ⬝ᵥ ((K*Q*K.transpose) *ᵥ b')=a ⬝ᵥ (Q *ᵥ b) := by
  intro a' b'
  have H := (actualFilling_stationary_norm_pressure_transport T K Q b tk).1
  change (T.transpose.mulVec a) ⬝ᵥ ((K*Q*K.transpose) *ᵥ (T.transpose.mulVec b))=_
  rw [H,actualFilling_dot_pair_transpose_vector,Matrix.mulVec_mulVec,tk,Matrix.one_mulVec]

def actualFillingOldWrittenHeightAngle (G : Cov2) (p : GraphSlopeField) (z : SpaceTimeModel) : ℝ :=
  let a := actualFillingTimeGraphConormal (p z)
  let t := actualFillingADMTimeCovector
  let Q := (G z)⁻¹
  let c : ℝ := -(t ⬝ᵥ (Q *ᵥ t))
  let k : ℝ := c^(-(1/2):ℝ)
  ((-k)*(a ⬝ᵥ (Q *ᵥ t)))/Real.sqrt (stationaryGraphPressure G p z)

theorem c30rTod5_the_same_written_old_stationary_angle_is_the_actual_pairing_with_its_temporal_observer
    (G : Cov2) (p : GraphSlopeField) (z : SpaceTimeModel) (c : ℝ)
    (S : (G z).transpose=G z) (U : IsUnit (G z).det) :
    actualFillingOldWrittenHeightAngle G p z= -chartB G z (stationaryGraphNormalCoord G p z)
      (graphActualTemporalObserver G (fun q=>axisRead 0 q+c) z) := by
  let σ : SpaceTimeModel→ℝ := fun q=>axisRead 0 q+c
  let t := actualFillingADMTimeCovector
  let a := actualFillingTimeGraphConormal (p z)
  let Q := (G z)⁻¹
  have R (i : Ix4) : graphActualClockCovector σ z i=t i := by
    change (fderiv ℝ σ z) (eAxis i)=t i
    have r : HasFDerivAt σ (axisRead 0) z := (axisRead 0).hasFDerivAt.add_const c
    rw [r.fderiv]
    cases i using Fin.cases <;> rfl
  have RT : graphActualClockCovector σ z=t := funext R
  have E : graphActualClockSquare G σ z= -(t ⬝ᵥ (Q*ᵥ t)) := by
    unfold graphActualClockSquare graphActualClockGradient
    rw [RT]
    rfl
  have V (i : Ix4) : graphActualTemporalObserver G σ z i=
      (-(graphActualClockSquare G σ z)^(-(1/2):ℝ))*(Q*ᵥ t) i := by
    unfold graphActualTemporalObserver graphActualClockGradient
    rw [RT]
    rfl
  have L := actualGraph_written_same_physical_normal_lowering G p z S U
    (graphActualTemporalObserver G σ z)
  change -(-(t ⬝ᵥ (Q*ᵥ t)))^(-(1/2):ℝ)*(a ⬝ᵥ (Q*ᵥ t))/
    Real.sqrt (stationaryGraphPressure G p z) =_
  rw [L,←E]
  change _= -(-(∑ i : Ix4,a i*graphActualTemporalObserver G σ z i)/
    Real.sqrt (stationaryGraphPressure G p z))
  simp only [V,dotProduct]
  calc
    _= -(graphActualClockSquare G σ z)^(-(1/2):ℝ)*
      (∑ i : Ix4,a i*(Q*ᵥ t) i)/Real.sqrt (stationaryGraphPressure G p z) := rfl
    _ = _ := by
      simp_rw [show ∀ i : Ix4,a i*(-(graphActualClockSquare G σ z)^(-(1/2):ℝ)*(Q*ᵥ t) i)=
          (-(graphActualClockSquare G σ z)^(-(1/2):ℝ))*(a i*(Q*ᵥ t) i) from fun i=>by ring,
        ←Finset.mul_sum]
      ring

def ActualFillingC2RegisteredGraphData.writtenOldAngle {A : ActualSpatialMetricAtlas B}
    (V : ActualFillingC2RegisteredGraphData A) (p : B) (y : SpaceModel) : ℝ :=
  actualFillingOldWrittenHeightAngle (V.G p) (V.slope p) (V.read p y)

set_option maxHeartbeats 0 in
theorem ActualFillingC2RegisteredGraphData.writtenOldAngle_is_one_physical_scalar_on_the_actual_chart_overlaps
    {A : ActualSpatialMetricAtlas B} (V : ActualFillingC2RegisteredGraphData A)
    (p q x : B) (X : x∈(A.chart p).source∩(A.chart q).source) :
    V.writtenOldAngle p (A.chart p x)=V.writtenOldAngle q (A.chart q x) := by
  let y := A.chart p x
  let z := A.chart q x
  let J := actualSpatialJacobian (A.transition p q) y
  let T := actualFillingStationaryBlock J
  let K := actualFillingStationaryBlock J⁻¹
  let G := V.G q (V.read q z)
  let H := V.G p (V.read p y)
  let a := actualFillingTimeGraphConormal (V.slope q (V.read q z))
  let ap := actualFillingTimeGraphConormal (V.slope p (V.read p y))
  let θ := actualFillingADMTimeCovector
  have m : H=T.transpose*G*T := V.metricChange p q x X
  have jU : IsUnit J.det := by
    apply isUnit_iff_ne_zero.mpr
    intro Z
    have N : H.det<0 := V.negative p y ((A.chart p).map_source X.1)
    rw [m,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
      show T.det=J.det from actualFilling_stationary_block_determinant J,Z,zero_mul,zero_mul] at N
    exact (lt_irrefl _ N)
  have gU : IsUnit G.det := isUnit_iff_ne_zero.mpr (V.negative q z ((A.chart q).map_source X.2)).ne
  have i : T*K=1 := by
    change actualFillingStationaryBlock J*actualFillingStationaryBlock J⁻¹=1
    rw [actualFilling_stationary_block_product,Matrix.mul_nonsing_inv _ jU,actualFilling_stationary_block_one]
  have f : ap=T.transpose.mulVec a := by
    unfold ap
    rw [show V.slope p (V.read p y)=J.transpose.mulVec (V.slope q (V.read q z)) from V.slopeChange p q x X]
    exact (actualFilling_stationary_block_conormal_pull_same J (V.slope q (V.read q z))).symm
  have h : H⁻¹=K*G⁻¹*K.transpose := by rw [m]; exact actualFilling_stationary_written_inverse_pull J G jU gU
  have th : T.transpose.mulVec θ=θ := actualFilling_stationary_block_transpose_keeps_its_literal_clock J
  have obs : θ ⬝ᵥ (H⁻¹*ᵥθ)=θ ⬝ᵥ (G⁻¹*ᵥθ) := by
    have k := c30rTod5_same_signed_metric_preserves_the_mixed_two_original_conormals T K G⁻¹ θ θ i
    rw [th,←h] at k
    exact k
  have apObs : ap ⬝ᵥ (H⁻¹*ᵥθ)=a ⬝ᵥ (G⁻¹*ᵥθ) := by
    have k := c30rTod5_same_signed_metric_preserves_the_mixed_two_original_conormals T K G⁻¹ a θ i
    rw [th,←f,←h] at k
    exact k
  have pp : V.writtenPressure p y=V.writtenPressure q z := V.writtenPressure_same_physical_point p q x X
  change -(-(θ ⬝ᵥ (H⁻¹*ᵥθ)))^(-(1/2):ℝ)*(ap ⬝ᵥ (H⁻¹*ᵥθ))/
      Real.sqrt (V.writtenPressure p y) =
    -(-(θ ⬝ᵥ (G⁻¹*ᵥθ)))^(-(1/2):ℝ)*(a ⬝ᵥ (G⁻¹*ᵥθ))/
      Real.sqrt (V.writtenPressure q z)
  rw [obs,apObs,pp]

/-- One continuous real angle on the actual closed filled manifold:
arbitrary neighboring original charts evaluate the same scalar of
the same height, temporal clock, and unit graph normal. -/
theorem ActualFillingC2RegisteredGraphData.the_global_old_angle_is_continuous_and_reads_its_same_original_graph_in_every_chart
    {A : ActualSpatialMetricAtlas B} (V : ActualFillingC2RegisteredGraphData A)
    (T : ∀ p y,y∈(A.chart p).target→((V.G p (V.read p y))⁻¹) 0 0<0) :
    let v := fun p=>V.writtenOldAngle p (A.chart p p)
    Continuous v ∧ ∀ p y,y∈(A.chart p).target→v ((A.chart p).symm y)=V.writtenOldAngle p y := by
  intro v
  have same (p : B) (y : SpaceModel) (Y : y∈(A.chart p).target) :
      v ((A.chart p).symm y)=V.writtenOldAngle p y := by
    let x := (A.chart p).symm y
    have U := V.writtenOldAngle_is_one_physical_scalar_on_the_actual_chart_overlaps x p x
      ⟨A.memSource x,(A.chart p).symm.map_source Y⟩
    exact U.trans (congrArg (V.writtenOldAngle p) ((A.chart p).right_inv Y))
  refine ⟨?_,same⟩
  apply continuous_iff_continuousAt.mpr
  intro p
  let e := A.chart p
  let O := e.target
  let G := fun y=>V.G p (V.read p y)
  let Q := fun y=>(G y)⁻¹
  let θ := actualFillingADMTimeCovector
  let a := fun y=>actualFillingTimeGraphConormal (V.slope p (V.read p y))
  have inv (i j : Ix4) : ContinuousOn (fun y=>Q y i j) O :=
    (actualMatrix_inverse_coefficient_contDiffOn O G (V.metricSmooth p)
      (fun y Y=>(V.negative p y Y).ne) i j).continuousOn
  have aa (i : Ix4) : ContinuousOn (fun y=>a y i) O := by
    cases i using Fin.cases with
    | zero => exact continuousOn_const
    | succ j => exact (V.slopeC1 p j).continuousOn.neg
  have dot (r t : SpaceModel→Ix4→ℝ) (rs : ∀ i,ContinuousOn (fun x=>r x i) O)
      (ts : ∀ i,ContinuousOn (fun x=>t x i) O) :
      ContinuousOn (fun x=>r x ⬝ᵥ (Q x *ᵥ t x)) O := by
    simp only [dotProduct,Matrix.mulVec]
    exact continuousOn_finset_sum _ (fun i _=>(rs i).mul
      (continuousOn_finset_sum _ (fun j _=>(inv i j).mul (ts j))))
  have cg : ContinuousOn (fun y=> -(θ ⬝ᵥ (Q y*ᵥθ))) O :=
    (dot (fun _=>θ) (fun _=>θ) (fun _=>continuousOn_const) (fun _=>continuousOn_const)).neg
  have cp : ContinuousOn (V.writtenPressure p) O := by
    apply ((dot a a aa aa).neg).congr
    intro y Y
    exact actualFilling_true_pressure_same_full_conormal_quadratic (V.G p) (V.slope p)
      (V.read p y) (V.inverseSymmetric p y Y)
  have f (y : SpaceModel) : -(θ ⬝ᵥ (Q y*ᵥθ))= -(Q y 0 0) := by
    change -(∑ i : Ix4,θ i*(∑ j : Ix4,Q y i j*θ j))=_
    rw [Fin.sum_univ_succ]
    simp only [θ,actualFillingADMTimeCovector,Fin.cases_zero,Fin.cases_succ,
      zero_mul,one_mul,Finset.sum_const_zero,add_zero]
    rw [Fin.sum_univ_succ]
    simp [θ,actualFillingADMTimeCovector]
  have pow : ContinuousOn (fun y=> (-(θ ⬝ᵥ (Q y*ᵥθ)))^(-(1/2):ℝ)) O := by
    intro y Y
    have P : 0< -(θ ⬝ᵥ (Q y*ᵥθ)) := by rw [f y]; exact neg_pos.mpr (T p y Y)
    have h : ContinuousAt (fun r : ℝ=>r^(-(1/2:ℝ))) (-(θ ⬝ᵥ (Q y*ᵥθ))) :=
      (Real.contDiffAt_rpow_const_of_ne (n:=∞) (p:=(-(1/2:ℝ))) P.ne').continuousAt
    let k : SpaceModel→ℝ := fun x=> -(θ ⬝ᵥ (Q x*ᵥθ))
    change ContinuousWithinAt ((fun r : ℝ=>r^(-(1/2:ℝ)))∘k) O y
    have K : ContinuousWithinAt k O y := cg y Y
    have Hk : ContinuousAt (fun r : ℝ=>r^(-(1/2:ℝ))) (k y) := h
    exact ContinuousAt.comp_continuousWithinAt (f:=k) Hk K
  have cv : ContinuousOn (V.writtenOldAngle p) O :=
    (pow.neg.mul (dot a (fun _=>θ) aa (fun _=>continuousOn_const))).div
      (Real.continuous_sqrt.comp_continuousOn cp)
      (fun y Y=>(Real.sqrt_pos.mpr (V.pressure p y Y)).ne')
  have n : e.source∈𝓝 p := e.open_source.mem_nhds (A.memSource p)
  have eq : v=ᶠ[𝓝 p] V.writtenOldAngle p∘e := by
    filter_upwards [n] with x X
    have R := same p (e x) (e.map_source X)
    rw [e.left_inv X] at R
    exact R
  have h : ContinuousAt (V.writtenOldAngle p∘e) p :=
    (cv.continuousAt (e.open_target.mem_nhds (e.map_source (A.memSource p)))).comp
      (e.continuousOn.continuousAt n)
  exact h.congr_of_eventuallyEq eq

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_written_old_stationary_angle_is_the_actual_pairing_with_its_temporal_observer
#print axioms EMClassification.Tod4.ActualFillingC2RegisteredGraphData.the_global_old_angle_is_continuous_and_reads_its_same_original_graph_in_every_chart
