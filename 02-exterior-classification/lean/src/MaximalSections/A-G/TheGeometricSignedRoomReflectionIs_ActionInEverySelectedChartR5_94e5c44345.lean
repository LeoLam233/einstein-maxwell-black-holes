import C30RTod5TheOwnSignedReflectionAndTrueCoordinateChangesCarryTheSameFourTensorR2
import C30RTod5TheSameActualFilledReflectionPreservesTheMaximalEquationAndForcesTheGraphEvenR4

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.SpinClifford Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {B I J : Type*} [TopologicalSpace B] [T2Space B] {d : B→ℝ}
variable {C : ActualPhysicalDoubleChartCover d I SpaceModel}
variable {η : ActualFillingDouble d→ActualFillingDouble d} {S : Set ℝ}

/-- The actual finite filling action is tested against every arbitrary
centered native chart of this one filling. Its true source and target
charts may differ from the prescribed reflected names; the physical
Jacobian is the derivative of the actual map in those charts. -/
theorem C30RTod5NativeReflectionReads.reflects_the_same_filled_physical_metric_in_each_selected_chart
    (R : C30RTod5NativeReflectionReads C η)
    (W : ActualSignedGenuineSharpPhysicalPieces (J:=J) C S)
    (s : ℝ) (hs : s∈S)
    (one : ∀ x : ActualFillingDouble d,∃ i,x∈(C.chart i).source ∧
      W.actualTensor s i (C.chart i x)=
        (R.physicalBlock i).transpose*W.actualTensor s (R.other i) (C.chart (R.other i) (η x))*R.physicalBlock i)
    (A : ActualSpatialMetricAtlas (ActualFillingDouble d)) (G : ActualFillingNativeADMAtlas A)
    (μ : ℝ) (j : ActualFillingDouble d→I) (chart : ∀ p,A.chart p=C.chart (j p))
    (eq : ∀ p y,y∈(A.chart p).target →
      G.metricAt μ p (actualFillingNativeADMRead p y)=W.actualTensor s (j p) y) :
    let _ : ChartedSpace SpaceModel (ActualFillingDouble d) := C.sameChartedSpace d
    C30RTod5TrueStationarySpatialAction A G μ η := by
  intro ch
  letI : ChartedSpace SpaceModel (ActualFillingDouble d) := ch
  letI : IsManifold CutModel ∞ (ActualFillingDouble d) := C.sameDoubleIsManifold d
  have smooth : ContMDiff CutModel CutModel ∞ η := R.true_smooth_on_the_same_repacked_atlas
  refine ⟨smooth,?_⟩
  intro p x X
  let q := η ((A.chart p).symm x)
  let i := j p
  let l := j q
  let k := R.other i
  let T := C.trueTransition k l
  let L := R.frame i
  let F := (A.chart q)∘η∘(A.chart p).symm
  let O := (C.chart i).target ∩ L ⁻¹' C.trueTransitionDomain k l
  have cp : A.chart p=C.chart i := chart p
  have cq : A.chart q=C.chart l := chart q
  have Oo : IsOpen O := (C.chart i).open_target.inter
    ((C.true_transition_domain_open k l).preimage L.continuous)
  have Y (y : SpaceModel) (U : y∈O) : y∈(A.chart p).target := by rw [cp]; exact U.1
  have xO : x∈O := by
    rw [cp] at X
    let w := (C.chart i).symm x
    have wi : w∈(C.chart i).source := (C.chart i).map_target X
    have qeq : η w=q := by change η ((C.chart i).symm x)=η ((A.chart p).symm x); rw [cp]
    have wl : η w∈(C.chart l).source := by rw [qeq,←cq]; exact A.memSource q
    obtain ⟨wk,wEq⟩ := R.reader i w wi
    have ex : C.chart i w=x := (C.chart i).right_inv X
    rw [ex] at wEq
    refine ⟨X,?_⟩
    change L x∈C.trueTransitionDomain k l
    have E : C.chart k (η w)=L x := wEq
    rw [←E]
    exact (C.true_transition_reads_the_same_point k l (η w) wk wl).1
  have reads (y : SpaceModel) (U : y∈O) :
      let w := (C.chart i).symm y
      w∈(C.chart i).source ∧ η w∈(C.chart k).source ∧ η w∈(C.chart l).source ∧
      C.chart i w=y ∧ C.chart k (η w)=L y ∧ F y=C.chart l (η w) := by
    intro w
    have wi : w∈(C.chart i).source := (C.chart i).map_target U.1
    obtain ⟨wk,wEq⟩ := R.reader i w wi
    have yw : C.chart i w=y := (C.chart i).right_inv U.1
    rw [yw] at wEq
    have UT : L y∈C.trueTransitionDomain k l := U.2
    have wl : (C.chart k).symm (L y)∈(C.chart l).source := UT.2
    rw [←wEq,(C.chart k).left_inv wk] at wl
    exact ⟨wi,wk,wl,yw,wEq,by change A.chart q (η ((A.chart p).symm y))=_; rw [cp,cq]⟩
  have cov : EqOn F (T ∘ L) O := by
    intro y U
    obtain ⟨wi,wk,wl,wy,wr,f⟩ := reads y U
    have t : (C.chart k).symm (L y)=η ((C.chart i).symm y) := by
      rw [←wr]
      exact (C.chart k).left_inv wk
    exact f.trans ((congrArg (C.chart l) t).symm)
  have fc : ContDiffOn ℝ 2 F O :=
    (((C.true_transition_smooth k l).comp L.contDiff.contDiffOn (fun y U=>U.2)).of_le (by simp)).congr cov
  have J (y : SpaceModel) (U : y∈O) :
      actualFillingStationaryBlock (actualSpatialJacobian F y)=
        actualFillingStationaryBlock (actualSpatialJacobian T (L y))*R.physicalBlock i := by
    have e : F=ᶠ[𝓝 y] (T ∘ L) := by
      filter_upwards [Oo.mem_nhds U] with y' Y'
      exact cov Y'
    have dT := ((C.true_transition_smooth k l).contDiffAt
        ((C.true_transition_domain_open k l).mem_nhds U.2)).differentiableAt (by simp)
    have dr := (dT.hasFDerivAt.comp y L.toContinuousLinearMap.hasFDerivAt).fderiv
    unfold actualSpatialJacobian C30RTod5NativeReflectionReads.physicalBlock
    rw [e.fderiv_eq,dr,c30rTod5_true_transfer_of_a_composite,actualFilling_stationary_block_product]
  refine ⟨q,O,Oo,xO,fun y U=>Y y U,fc,?_,?_⟩
  · intro y U
    let w := (C.chart i).symm y
    obtain ⟨wi,wk,wl,wy,wr,f⟩ := reads y U
    have eye : F y∈(A.chart q).target := by rw [cq,f]; exact (C.chart l).map_source wl
    have iso := (C.true_stationary_overlap_blocks k l k (η w) wk wl wk).2.2.2
    have detT : (actualFillingStationaryBlock (actualSpatialJacobian T (L y))).det≠0 := by
      rw [←wr]
      exact iso.ne_zero
    have detL : (R.physicalBlock i).det≠0 := by
      unfold C30RTod5NativeReflectionReads.physicalBlock
      rw [actualFilling_stationary_block_determinant]
      exact c30rTod5_actual_frame_transfer_has_nonzero_determinant L
    have det : (actualSpatialJacobian F y).det≠0 := by
      rw [←actualFilling_stationary_block_determinant,J y U,Matrix.det_mul]
      exact mul_ne_zero detT detL
    refine ⟨eye,?_,det⟩
    change (A.chart q).symm (F y)=η ((A.chart p).symm y)
    have h₁ : (A.chart q).symm (F y)=(C.chart l).symm (C.chart l (η w)) :=
      (congrArg ((A.chart q).symm : SpaceModel→ActualFillingDouble d) f).trans (by rw [cq])
    have h₂ : η w=η ((A.chart p).symm y) := by
      change η ((C.chart i).symm y)=η ((A.chart p).symm y)
      rw [cp]
    exact h₁.trans (((C.chart l).left_inv wl).trans h₂)
  · intro y U
    let w := (C.chart i).symm y
    obtain ⟨wi,wk,wl,wy,wr,f⟩ := reads y U
    have eye : F y∈(A.chart q).target := by rw [cq,f]; exact (C.chart l).map_source wl
    let P := actualFillingStationaryBlock (actualSpatialJacobian T (L y))
    let X := actualFillingStationaryBlock (actualSpatialJacobian F y)
    have y_w : C.chart i w=y := wy
    have y_r : C.chart k (η w)=L y := wr
    have a : W.actualTensor s i y=
        (R.physicalBlock i).transpose*W.actualTensor s k (L y)*R.physicalBlock i := by
      have h := R.physical_reflection_congruence_on_every_chart W s hs w (one w) i wi
      change W.actualTensor s i (C.chart i w)=
        (R.physicalBlock i).transpose*W.actualTensor s k (C.chart k (η w))*R.physicalBlock i at h
      simpa only [y_w,y_r] using h
    have b : W.actualTensor s k (L y)=P.transpose*W.actualTensor s l (C.chart l (η w))*P := by
      have h := W.glued_covariance hs k l (η w) ⟨wk,wl⟩
      change W.actualTensor s k (C.chart k (η w))=
        (actualFillingStationaryBlock (actualSpatialJacobian T (C.chart k (η w)))).transpose *
        W.actualTensor s l (C.chart l (η w)) *
        actualFillingStationaryBlock (actualSpatialJacobian T (C.chart k (η w))) at h
      rw [y_r] at h
      exact h
    have jX : X=P*R.physicalBlock i := J y U
    change G.metricAt μ p (actualFillingNativeADMRead p y)=
      X.transpose*G.metricAt μ q (actualFillingNativeADMRead q (F y))*X
    rw [eq p y (Y y U),eq q (F y) eye,jX,f]
    change W.actualTensor s i y=
      (P*R.physicalBlock i).transpose*W.actualTensor s l (C.chart l (η w))*(P*R.physicalBlock i)
    rw [a,b]
    simp only [Matrix.transpose_mul,Matrix.mul_assoc]

#print axioms C30RTod5NativeReflectionReads.reflects_the_same_filled_physical_metric_in_each_selected_chart
end
end EMClassification.Tod4
