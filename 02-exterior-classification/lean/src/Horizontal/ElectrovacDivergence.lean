import C30RSeatHorizontalRankDivergence
import C30RSeatHorizontalRegisteredGerm
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



theorem c30rDivergenceMetricGerm (G A:Cov2) (N:SpaceTimeModel→SpaceTimeModel) (z:SpaceTimeModel)
    (eq:G=ᶠ[𝓝 z]A):chartVectorDivergence G N z=chartVectorDivergence A N z := by
  have d (i j k:Ix4):chartPartial (fun x=>G x i j) z k=chartPartial (fun x=>A x i j) z k:=by
    have oe:(fun x=>G x i j)=ᶠ[𝓝 z](fun x=>A x i j):=eq.mono (fun _ h=>congrArg (fun a:R4=>a i j) h)
    exact DFunLike.congr_fun oe.fderiv_eq _
  have Γ (i j k:Ix4):christoffel G z i j k=christoffel A z i j k:=by
    simp only [christoffel,eq.self_of_nhds,d]
  simp only [chartVectorDivergence,Γ]

/-- A single genuine stationary electrovac chart and primitive on an open
room, together with the exact coefficient and normal-divergence readings
of the registered metric on the very same original graph product.
There is no free four-dimensional metric jet or independently chosen
normal in this statement. -/
def c30rRegisteredNormalRoom (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (w:SpaceModel→ℝ) (z:SpaceTimeModel):Prop :=
  ∃ (q:H.outside) (W:ActualAffinePhysicalBox H q) (l:SpaceTimeModel→V4) (F:SpaceTimeModel→SpaceTimeModel),
    W.c30rPositive Q ∧ W.c30rPrimitive Q s l ∧ (∀i,translationInvariantOn (eAxis 0) (fun x=>l x i) W.dom) ∧
    (∀ x∈W.dom,actualPhysicalChi H Q.a Q.b Q.ψ s (W.read x).val≠0→
      (∃ R:R4,IsUnit R.det ∧ W.c30rMetric Q l (Real.arccos s) x=R.transpose*ηLorentzFour*R) ∧
      ActualRotationAt W.metric (W.originalErnst Q.a Q.b Q.ψ) (W.originalPhi Q.a Q.b) W.originalMaxwell
        (W.originalCorrected Q.a Q.b) (fun _=>l) (Real.arccos s) x) ∧
    ContDiffAt ℝ ∞ F z ∧ (∀(x:SpaceTimeModel)(t:ℝ),F (x+t • eAxis 0)=F x+t • eAxis 0) ∧
    (∀ᶠ x in 𝓝 z,F x∈W.dom ∧ c30rOriginalBoxRead W (F x)=c30rSourceRoom D p x) ∧
    IsUnit (actualChartJacobian F z).det ∧
    let v:=c30rReadOne F l
    let A:=actualCoordinatePull F (W.c30rMetric Q l (Real.arccos s))
    let G:=c30rGSharpFromOriginal D Q p s
    let n:=c30rTrueRankedNormal D Q p s v (c30rHeightSlope w)
    (c30rSourceRankField D Q p s v=ᶠ[𝓝 z]A) ∧
    c30rSourceL D Q p s z^(1/3:ℝ)*chartVectorDivergence A n z=chartVectorDivergence G (stationaryGraphNormalCoord G (c30rHeightSlope w)) z

theorem c30rOneActualElectrovacRoomPaysDivergence
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H)
    (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (w:SpaceModel→ℝ) (z:SpaceTimeModel)
    (hz:c30rInsideSource H p z) (hf:c30rOriginalF H (c30rSourceRoom D p z)<1)
    (dd:DifferentiableAt ℝ (fderiv ℝ w) (c30rSpatialProjection z))
    (hp:0<stationaryGraphPressure (c30rGSharpFromOriginal D Q p s) (c30rHeightSlope w) z):
    c30rRegisteredNormalRoom D Q p s w z := by
  let r:=c30rSourceRoom D p
  have inD:r z∈H.outside:=(D.product (_,_)).property
  let q:H.outside:=⟨r z,inD⟩
  obtain ⟨W,orient,room,fam⟩:=Q.local_physical_action q
  let u:=actualAxisRepack.symm (0,W.q)
  have hu:u∈W.dom:=(actual_affineTimeCell_geometry _ _ W.radius_pos).2.2.1
  have meet:c30rOriginalBoxRead W u=r z:=congrArg Subtype.val W.center
  obtain ⟨l,good,st⟩:=c30rGenuineBoxHasStationaryPrimitive W Q fam.some s
  obtain ⟨F,fu,fs,time,phys⟩:=c30rGraphProductRereadsActualAffineGauge D p z hz W u hu meet
  have wn (x:SpaceTimeModel) (hx:x∈W.dom):l x 0=1-(registeredAngleDenPoly (W.c30rU Q)).eval x s:=by
    rw [actual_registered_den_poly_eval,W.c30rPhysicalChi_read Q s x hx];exact good.2.1 x hx
  obtain ⟨_,_,_,_,_,field⟩:=actual_classification_c30r_local_action W.dom W.metric
    (W.originalErnst Q.a Q.b Q.ψ) (W.originalPhi Q.a Q.b) W.originalMaxwell (W.originalCorrected Q.a Q.b)
    room (W.originalPhi_stationary Q.a Q.b Q.aFlow Q.bFlow) W.originalMaxwell_stationary s hs.1 hs.2 l good.1 wn good.2.2
  let v:=c30rReadOne F l
  let A:=actualCoordinatePull F (W.c30rMetric Q l (Real.arccos s))
  let n:=c30rTrueRankedNormal D Q p s v (c30rHeightSlope w)
  have same:c30rSourceRankField D Q p s v=ᶠ[𝓝 z]A:=c30rRankGermIsPullOfRegisteredElectrovac D Q p s hs z hz W l F fs time phys
  obtain ⟨norm,vd,vt⟩:=c30rPhysicalSourceGaugeSuppliesItsOwnJets D Q p s z W l good st F fs time phys
  have lp:0<c30rSourceL D Q p s z:=c30rTrueGlobalLPositive Q s hs _ hf
  have av:=(c30rTrueSourceFourVolumeAfterRank D Q p s hs v z hz hf norm.self_of_nhds).1
  have az:(A z).det≠0:=by
    rw [←same.self_of_nhds,av]
    exact mul_ne_zero (pow_ne_zero _ (Real.rpow_pos_of_pos lp _).ne') (c30rTrueSharpChartNegativeDet D Q p s hs _ z hz hf hp).ne
  have jac:IsUnit (actualChartJacobian F z).det:=by
    apply isUnit_iff_ne_zero.mpr;intro no;apply az
    change ((actualChartJacobian F z).transpose*W.c30rMetric Q l (Real.arccos s) (F z)*actualChartJacobian F z).det=0
    rw [Matrix.det_mul,no,mul_zero]
  refine ⟨q,W,l,F,orient,good,st,fun x hx chi=>field x hx (fun e=>chi ((W.c30rPhysicalChi_read Q s x hx).symm.trans e)),fs,time,phys,jac,same,?_⟩
  rw [←c30rDivergenceMetricGerm _ A n z same]
  exact c30rOriginalRankDivergenceEqualsSharp D Q p s hs w z hz hf dd hp v norm vd vt

#print axioms c30rOneActualElectrovacRoomPaysDivergence
end
end EMClassification.Tod4
