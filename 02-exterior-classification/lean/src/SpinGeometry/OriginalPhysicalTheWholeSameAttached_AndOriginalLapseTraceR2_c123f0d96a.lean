import C30RSeatSpin.OriginalPhysicalTheSameActualMeasuredDoubleHasItsTotallyGeodesicOriginalBoundarySpheresAtEveryMarkedSeamR2
import C30RSeatSpin.OriginalPhysicalTheSameActualAttachedFiniteFaceRetainsItsTwoMetricReflectionsAndTheOriginalZeroLapseR2

/-! All finite faces of the one real attached measured double use their
old angular labels and its chosen original signed chart at the point.
The signed cutoff is exactly the actual scaled radial coordinate as in
the original measured Dirac construction. This single receipt retains
the previously hidden original zero lapse and both regular metric
reflections in addition to the actual geodesic face of h. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Filter Matrix Tod4 SpinEnd SpinClifford RestHarmonic Recovery ChartCovariance
  StationaryRicci StationaryTransform PairedGeometry
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
local notation "ax" => EMClassification.Tod3.C30RSeatFlux.originalCylinderAxisCL
variable {M S I X Z:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
  [TopologicalSpace X][ChartedSpace V X][TopologicalSpace Z]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem c30rTod2_all_the_same_original_measured_finite_boundary_spheres_have_their_actual_geodesic_metric_and_both_reflections_and_their_original_zero_lapse
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (unit:N.a=1)(ea:N.electric=Qe.a)(eb:N.magnetic=Qe.b)(et:N.twist=Qe.ψ)
    (θ:ℝ)(w:Q→ℝ)(gap:∀z∈H.outside,c30rOriginalF H z<1)
    (Y:I→Type*)[∀i,TopologicalSpace (Y i)](ch:∀i,ChartedSpace Ω (Y i))(e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))
    (T:C30RTod2ActualFinitePhysicalRoomTable N Qe θ w Y ch e)
    (U:Set X)[Nonempty U](D:ActualPhysicalSphericalSeamNormalCover X I U)(ρ:X≃ₜX)(r:X→ℝ)(pr:X→Z)(old:Q→Z)(V₀:I→Set Z)
    (B:C30RTod2TheActualFullFiniteCrossingAtlas N Qe θ w Y ch e T U D.originalOpen ρ r pr old V₀)
    (A:ActualSpatialMetricAtlas X)
    (sameRooms:D.O=B.rooms)(sameTime:∀i x,D.t i x=8*r x)
    (side:U={x|0<r x})(flip:∀x,r (ρ x)= -r x)(fix:∀x,r x=0→ρ x=x)
    (pays:∀x,x∉U→ρ x∉U→∃j,x∈(B.K j).chart.source ∧ A.chart x=(B.K j).chart ∧ A.metric x=(B.K j).gram)
    (angle:∀i,Y i≃ₜActualEndUnitSphere)
    (η:(m:M)→TVec m)(slot:Q→ActualPairSlot):
    letI:=H.actualOrbitChartedSpace
    letI:=H.actualOrbitIsManifold
    let σ:Q→H.actualOutsideOpen:=fun q=>N.product (w q,q)
    let κ:Q→M:=fun q=>(σ q).val
    let met:=knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H N σ
    let lapse:=fun q=> -met (κ q) (η (κ q)) (N.a⁻¹ • H.T (κ q))
    (∀q,H.actualOrbitProjection (σ q)=q) → ContMDiff CutModel STModel ∞ σ →
    (∀q,met (κ q) (η (κ q)) (η (κ q))= -1) →
    (∀q v,met (κ q) (η (κ q)) (mfderiv CutModel STModel κ q v)=0) →
    (∀q,(slot q).n=lapse q ∧ (slot q).p= -(knActualDiracSecondPotentialOnTheGenuineSection H N σ q).re ∧ 0<lapse q) →
    (∀i,Nonempty ({x:X|x∈B.rooms i ∧ r x=0}≃ₜActualEndUnitSphere)) ∧
    (∀x,r x=0→∃! i,x∈B.rooms i) ∧ (∀x,ρ x=x↔r x=0) ∧
    ∀i x,x∈B.rooms i→ r x=0→
      ∃m:Σ j,↥(T.marks j),m.1=i ∧ x∈(B.K m).chart.source ∧
        A.chart x=(B.K m).chart ∧ A.metric x=(B.K m).gram ∧
        A.chart x x 0=0 ∧
        C30RTod2ActualFixedFaceHasItsOwnGeodesicAndNormalGram (A.metric x) (A.chart x x) ∧
        let R:=T.writers m.1 m.2.val
        let k₀:=actualSpinOnlyThePositivePartOfTheSameFiniteCrossing U D.originalOpen B.π (A.chart x)
        actualGraphFaceMetricPull R.parameterZero=R.parameterZero ∧
        (∃ Gb:Cov2,(∀i j,ContDiffOn ℝ ∞ (fun z=>Gb z i j) R.ambient) ∧
          (∀z∈R.ambient,actualGraphFaceMetricPull Gb z=Gb z) ∧
          ∀z∈k₀.target,
            let j:=actualStationaryGraphWrittenInclusion R.roof
            (∀u v,chartB Gb (j z) u v=(c30rGlobalL Qe 0 (κ (k₀.symm z)))^(2/3:ℝ)*
              chartB R.parameterZero (j z) u v) ∧
            actualStationaryGraphWrittenMetric Gb R.roof z=A.metric x z) ∧
        ∃(W:Set V)(n:V→ℝ),IsOpen W ∧ A.chart x x∈W ∧ W⊆(A.chart x).target ∧
          ContDiffOn ℝ ∞ n W ∧ n (A.chart x x)=0 ∧ ∀z∈W∩k₀.target,n z=lapse (k₀.symm z):=by
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
  intro σ κ met lapse sec ss normal orth read
  obtain ⟨spheres,unique,fixed,point⟩:=
    c30rTod2_the_same_measured_final_double_has_its_original_totally_geodesic_sphere_on_every_real_finite_label
      N Qe θ w Y ch e T U D.originalOpen ρ r pr old V₀ B A side flip fix pays angle
  refine ⟨spheres,unique,fixed,?_⟩
  intro i x xi zero
  obtain ⟨m,mi,xm,cm,gm,zx,geom⟩:=point i x xi zero
  let K:=B.K m
  have book:=B.actual m
  obtain ⟨_,_,_,_,Ks,_,_,Kr,_,_,_,_,_,_,_,_,_,_⟩:=B.actual m
  have rCoord(z:X)(hz:z∈K.chart.source):(K.chart z) 0=2*T.a m.1*r z:=by
    obtain ⟨t,_⟩:=(Ks z).mp hz
    have e₁:=congrArg Prod.fst (Kr ⟨z,t⟩)
    change K.chart z 0=2*T.a m.1*(B.J m.1 ⟨z,t⟩).2.val at e₁
    rw [B.radial] at e₁
    exact e₁
  let d:=4/T.a m.1
  have dp:0<d:=div_pos (by norm_num) (T.ap m.1)
  have written(z:V)(hz:z∈(A.chart x).target):
      (A.chart x).symm z∈D.O m.1 ∧ D.t m.1 ((A.chart x).symm z)=d*z 0:=by
    rw [cm] at hz ⊢
    let y:=K.chart.symm z
    have yp:y∈K.chart.source:=K.chart.map_target hz
    have kr:r y*(2*T.a m.1)=z 0:=by
      rw [mul_comm,←rCoord y yp,K.chart.right_inv hz]
    refine ⟨sameRooms.symm ▸ ((Ks y).mp yp).choose,?_⟩
    rw [sameTime]
    change 8*r y=(4/T.a m.1)*z 0
    rw [←kr]
    field_simp [(T.ap m.1).ne'] <;> ring
  refine ⟨m,mi,xm,cm,gm,zx,geom,?_⟩
  exact c30rTod2_the_actual_finite_face_of_the_same_measured_final_section_retains_both_original_metric_reflections_and_its_true_zero_lapse
    N Qe θ unit ea eb et gap w (ch m.1) (T.reg m.1) (T.c m.1) (T.a m.1) m.2.val (T.writers m.1 m.2.val)
    D B.π ρ (B.rooms m.1) (B.J m.1) (B.angle m) K book A x m.1 d dp cm gm zx written η slot sec ss normal orth read

end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod2_all_the_same_original_measured_finite_boundary_spheres_have_their_actual_geodesic_metric_and_both_reflections_and_their_original_zero_lapse
