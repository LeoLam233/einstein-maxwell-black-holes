import C30RTod5BadRoomFromActualGraphsR3
import C30RTod5TheOriginalFillingADMPathFieldsComeFromItsOwnCenteredPhysicalMetricR4
import C30RTod5TheGenuineSignedTerminalChangeCarriesItsOwnPhysicalCappedTubeR2
import C30RTod5GenuineSameFillingOnClosedParametersR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryTransform
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

/-- The intrinsic old ADM pair of the actual filled metric can be
evaluated with the true differential in any chart of that very
filling. The chart selected at the event by the graph atlas may
vary discontinuously. The tensor itself uses its smooth written
entries in a fixed material room, including across its signed
terminal join. -/
theorem c30rTod5_the_same_actual_filled_ADM_pair_uses_each_prescribed_physical_room_and_its_true_tangent_columns
    {B I J : Type*} [TopologicalSpace B] [T2Space B] {d : B→ℝ}
    (C : ActualPhysicalDoubleChartCover d I SpaceModel)
    {S : Set ℝ} (W : ActualSignedGenuineSharpPhysicalPieces (J:=J) C S)
    (s : ℝ) (hs : s∈S) :
    let X := ActualFillingDouble d
    let _ : ChartedSpace SpaceModel X := C.sameChartedSpace d
    ∀ (A : ActualSpatialMetricAtlas X) (D : ActualFillingNativeADMAtlas A)
      (j : X→I) (chart : ∀ p,A.chart p=C.chart (j p))
      (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
      (hq : ∀ p,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (A.chart p) (A.chart p).source)
      (Lor : ∀ p y,y∈(A.chart p).target→∃ J : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀ u v,actualFillingPair4 (D.metricAt 0 p (actualFillingNativeADMRead p y)) u v=
          graphMinkowskiPair (J u) (J v))
      (time : ∀ p y,y∈(A.chart p).target→((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) 0 0<0)
      (cross : ∀ p y,y∈(A.chart p).target→∀ i : Ix3,
        ((D.metricAt 0 p (actualFillingNativeADMRead p y))⁻¹) i.succ 0=0)
      (same : ∀ p y,y∈(A.chart p).target→
        D.metricAt 1 p (actualFillingNativeADMRead p y)=W.actualTensor s (j p) y),
      let a := c30rTod5ActualIntrinsicOldADMLapse A D
      let h := c30rTod5ActualIntrinsicOldADMSpatialMetric A D
      let Z := c30rTod5ActualIntrinsicOldADMShift A D
      ∀ (k : I) (p : X),p∈(C.chart k).source→∀ (u v : ℝ×SpaceModel),
        let K := mfderiv CutModel 𝓘(ℝ,SpaceModel) (C.chart k) p
        filledADMShiftPair (a p) (h p) (Z p) 1 u v=
          actualFillingPair4 (W.actualTensor s k (C.chart k p))
            (actualAxisRepack.symm (u.1,K u.2)) (actualAxisRepack.symm (v.1,K v.2)) := by
  intro X inst A D j chart he hq Lor time cross same a h Z k p P u v K
  letI : ChartedSpace SpaceModel X := inst
  letI : IsManifold CutModel ∞ X := C.sameDoubleIsManifold d
  let i := j p
  let x := A.chart p p
  let Jp := c30rTod5ActualCenteredADMChartDerivative A p
  let R := C.trueTransition i k
  let T := fderiv ℝ R x
  have cp : A.chart p=C.chart i := chart p
  have pp : p∈(A.chart p).source := A.memSource p
  have Pi : p∈(C.chart i).source := cp ▸ pp
  have Y : x∈(A.chart p).target := (A.chart p).map_source pp
  have yp : x=C.chart i p := congrArg (fun f : OpenPartialHomeomorph X SpaceModel=>f p) cp
  have S : x∈C.trueTransitionDomain i k := yp.symm ▸ (C.true_transition_reads_the_same_point i k p Pi P).1
  have M : MDifferentiableAt CutModel 𝓘(ℝ,SpaceModel) (A.chart p) p :=
    ((hq p).contMDiffAt ((A.chart p).open_source.mem_nhds pp)).mdifferentiableAt (by simp)
  have C' : DifferentiableAt ℝ R x :=
    ((C.true_transition_smooth i k).contDiffAt
      ((C.true_transition_domain_open i k).mem_nhds S)).differentiableAt (by simp)
  have Q : (C.chart k : X→SpaceModel)=ᶠ[𝓝 p] (R∘A.chart p) := by
    filter_upwards [((C.chart i).open_source.inter (C.chart k).open_source).mem_nhds ⟨Pi,P⟩] with q H
    exact ((C.true_transition_reads_the_same_point i k q H.1 H.2).2.symm.trans
      (congrArg R (congrArg (fun e : OpenPartialHomeomorph X SpaceModel=>e q) cp).symm))
  have KJ : K=T.comp Jp := by
    let f : X→SpaceModel := A.chart p
    have q₀ : mfderiv CutModel 𝓘(ℝ,SpaceModel) (C.chart k) p=
        mfderiv CutModel 𝓘(ℝ,SpaceModel) (R∘f) p := by
      have eq := Q.mfderiv_eq (I:=CutModel) (I':=𝓘(ℝ,SpaceModel))
      apply ContinuousLinearMap.ext
      intro v
      have atv := DFunLike.congr_fun eq v
      exact atv
    have rD : MDifferentiableAt 𝓘(ℝ,SpaceModel) 𝓘(ℝ,SpaceModel) R (f p) :=
      C'.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    have q₁ := mfderiv_comp p rD M
    rw [mfderiv_eq_fderiv] at q₁
    exact q₀.trans q₁
  let E := actualFillingStationaryBlock (actualSpatialTransferMatrix T)
  have tr : actualSpatialJacobian (fun y=>C.chart k ((C.chart i).symm y)) (C.chart i p)=
      actualSpatialTransferMatrix T := by
    unfold actualSpatialJacobian
    rw [show (fun y=>C.chart k ((C.chart i).symm y))=R from rfl,←yp]
  have Cong : W.actualTensor s i x=E.transpose*W.actualTensor s k (C.chart k p)*E := by
    have G := W.glued_covariance hs i k p ⟨Pi,P⟩
    let A' := actualFillingStationaryBlock
      (actualSpatialJacobian (fun y=>C.chart k ((C.chart i).symm y)) (C.chart i p))
    change W.actualTensor s i (C.chart i p)=A'.transpose*W.actualTensor s k (C.chart k p)*A' at G
    have E' : A'=E := congrArg actualFillingStationaryBlock tr
    rwa [E',←yp] at G
  let w₁ := actualAxisRepack.symm (u.1,Jp u.2)
  let w₂ := actualAxisRepack.symm (v.1,Jp v.2)
  have action (a : ℝ) (v : SpaceModel) :
      actualFillingHeightMatrixApply E (actualAxisRepack.symm (a,Jp v))=
        actualAxisRepack.symm (a,K v) := by
    apply actualAxisRepack.injective
    rw [c30rTod5_true_stationary_matrix_keeps_time_and_moves_only_the_native_spatial_columns T,
      ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply,KJ]
    rfl
  have P₀ := (c30rTod5_the_same_true_filling_produces_its_actual_intrinsic_ADM_path_fields_and_exact_graph_pair
    A D he hq Lor time cross).2.2 p 1 u v
  calc
    _ = chartB (D.metricAt 1 p) (actualFillingNativeADMRead p x) w₁ w₂ := P₀
    _ = actualFillingPair4 (W.actualTensor s i x) w₁ w₂ := by
      have Y' : x∈(C.chart i).target := by rw [←cp]; exact Y
      have sym : (D.metricAt 1 p (actualFillingNativeADMRead p x)).transpose=
          D.metricAt 1 p (actualFillingNativeADMRead p x) := by
        rw [same p x Y]
        exact (W.physical_sign_and_frame hs (i:=i) Y').2.1
      have slots (a b : Ix4) : D.metricAt 1 p (actualFillingNativeADMRead p x) a b=
          D.metricAt 1 p (actualFillingNativeADMRead p x) b a :=
        congrArg (fun M : Matrix Ix4 Ix4 ℝ=>M a b) sym.symm
      rw [←c30rLead14_filling_pair_reads_the_same_symmetric_written_matrix _ _ w₁ w₂ slots,same p x Y]
    _ = _ := by
      rw [Cong,actualFilling_matrix_pair_same_congruence]
      exact congrArg₂ (actualFillingPair4 (W.actualTensor s k (C.chart k p)))
        (action u.1 u.2) (action v.1 v.2)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_same_actual_filled_ADM_pair_uses_each_prescribed_physical_room_and_its_true_tangent_columns
