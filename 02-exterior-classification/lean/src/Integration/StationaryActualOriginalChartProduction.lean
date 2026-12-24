import integration_tod3.StationaryActualBoxCorrectedClosure
import integration_tod3.StationaryActualBoxErnst
import integration_tod3.StationaryActualC30RLocalAction
import TOD4_ACTUAL_AF_MAXWELL_FROM_ORIGINAL_INPUT
import integration_tod3.StationaryActualOrientedPhysicalBox

/-! C30R original data production: the written §5 local transform
consumes the original classified physical spacetime itself, its
one selected orientation, and its common global potentials. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryRicci StationaryTransform StationaryPrimitive
open scoped Topology ContDiff Manifold BigOperators
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {H : ClassificationInput (M:=M) (S:=S)} {p : H.outside}

theorem ActualAffinePhysicalBox.originalCorrected_stationary (W : ActualAffinePhysicalBox H p)
    (a b : M→ℝ)
    (sa : ∀ x∈H.outside,∀ t,a (H.flow.eval t x)=a x)
    (sb : ∀ x∈H.outside,∀ t,b (H.flow.eval t x)=b x) (i j : Ix4) :
    translationInvariantOn (eAxis 0) (fun y=>W.originalCorrected a b y i j) W.dom := by
  have mg := W.stationary_original_tensor H.g H.metric_stationary
  have mf := W.stationary_original_tensor H.F H.field_stationary
  have mD := actual_hodge_written_stationary W.metric (W.pullOriginal H.F) W.dom mg mf
  have mk := W.killing_stationary
  have ml := actual_hodge_written_stationary W.metric W.killing W.dom mg mk
  intro t x hx ht
  have F : W.originalMaxwell (x+t • eAxis 0) i j=W.originalMaxwell x i j :=
    congrArg₂ Complex.mk (mf i j t x hx ht) (mD i j t x hx ht)
  have K : actualWrittenComplexField W.metric W.killing (x+t • eAxis 0) i j=
      actualWrittenComplexField W.metric W.killing x i j :=
    congrArg₂ Complex.mk (mk i j t x hx ht) (ml i j t x hx ht)
  have phi : W.originalPhi a b (x+t • eAxis 0)=W.originalPhi a b x :=
    congrArg₂ Complex.mk (W.scalar_stationary a sa t x hx ht) (W.scalar_stationary b sb t x hx ht)
  change actualWrittenComplexField W.metric W.killing (x+t • eAxis 0) i j-
    2*star (W.originalPhi a b (x+t • eAxis 0))*W.originalMaxwell (x+t • eAxis 0) i j=
    actualWrittenComplexField W.metric W.killing x i j-
    2*star (W.originalPhi a b x)*W.originalMaxwell x i j
  rw [K,F,phi]

theorem ActualAffinePhysicalBox.originalCorrected_skew (W : ActualAffinePhysicalBox H p)
    (o : ActualOrientationOn H.outside)
    (orient : ∀ x∈W.dom,0<o.sign p.val (W.coordinates x)*(actualChartJacobian W.coordinates x).det)
    (a b : M→ℝ)
    (ha : ∀ x∈H.outside,HasMFDerivAt STModel RModel a x (H.F x (H.T x)))
    (hb : ∀ x∈H.outside,HasMFDerivAt STModel RModel b x (Tod4.actualOrientedDual o H.g H.F x (H.T x)))
    (x : SpaceTimeModel) (hx : x∈W.dom) :
    skew (W.originalCorrected a b x) := by
  have dx := W.chart_original_domain hx
  have pk := actual_oldCorrected_pair_production H o a b p.val (W.coordinates x) dx.1 dx.2
    (ha _ dx.2) (hb _ dx.2)
  have hR := actual_coordinatePull_alt _ W.coordinates x pk.1.2.1
  have hI := actual_coordinatePull_alt _ W.coordinates x pk.2.2.1
  have r : readRealTwo (W.originalCorrected a b) x =
      actualCoordinatePull W.coordinates (actualOldCorrectedRe H o a b p.val) x := by
    ext i j
    exact (W.originalCorrected_reads_old o orient a b x hx i j).1
  have d : readImagTwo (W.originalCorrected a b) x =
      actualCoordinatePull W.coordinates (actualOldCorrectedIm H o a b p.val) x := by
    ext i j
    exact (W.originalCorrected_reads_old o orient a b x hx i j).2
  have hRead : W.originalCorrected a b x=
      actualComplexPair (readRealTwo (W.originalCorrected a b)) (readImagTwo (W.originalCorrected a b)) x := by
    funext i j
    apply Complex.ext <;> rfl
  rw [hRead]
  exact actual_complexPair_skew _ _ x (by rw [r]; exact hR) (by rw [d]; exact hI)

theorem ActualAffinePhysicalBox.produces_originalRotationChart
    (W : ActualAffinePhysicalBox H p) (o : ActualOrientationOn H.outside)
    (orient : ∀ x∈W.dom,0<o.sign p.val (W.coordinates x)*(actualChartJacobian W.coordinates x).det)
    (a b ψ : M→ℝ)
    (ha : ∀ x∈H.outside,HasMFDerivAt STModel RModel a x (H.F x (H.T x)))
    (hb : ∀ x∈H.outside,HasMFDerivAt STModel RModel b x (Tod4.actualOrientedDual o H.g H.F x (H.T x)))
    (hψ : ∀ x∈H.outside,HasMFDerivAt STModel RModel ψ x
      (Tod4.actualCorrectedTwistTwo H o a b x (H.T x)))
    (sa : ∀ x∈H.outside,∀ t,a (H.flow.eval t x)=a x)
    (sb : ∀ x∈H.outside,∀ t,b (H.flow.eval t x)=b x)
    (sψ : ∀ x∈H.outside,∀ t,ψ (H.flow.eval t x)=ψ x) :
    ActualOriginalRotationChart W.dom W.metric (W.originalErnst a b ψ) (W.originalPhi a b)
      W.originalMaxwell (W.originalCorrected a b) := by
  have geo := actual_affineTimeCell_geometry W.q W.radius W.radius_pos
  have Q := W.originalErnst_connected o orient a b ψ ha hb hψ
  have P := W.originalPhi_connected o orient a b ha hb
  refine {
    ernst := {
      isOpen := geo.1
      convex := geo.2.1
      anchor := geo.2.2.2.1
      project := geo.2.2.2.2
      ernstSmooth := Q.1
      Hsmooth := W.originalCorrected_smooth a b P.1
      ernstStationary := W.originalErnst_stationary a b ψ sa sb sψ
      Hstationary := W.originalCorrected_stationary a b sa sb
      frame := W.metric_frame
      Hskew := W.originalCorrected_skew o orient a b ha hb
      Hdual := W.originalCorrected_dual a b
      Hclosed := W.originalCorrected_closed o orient a b ha hb
      Hcontract := Q.2 }
    gSmooth := W.pull_smooth H.g H.g_smooth
    gStationary := W.stationary_original_tensor H.g H.metric_stationary
    gSymm := actual_coordinatePull_symmetric _ W.coordinates (original_written_metric_is_symmetric H p.val)
    gNeg := W.metric_negative
    phiSmooth := P.1
    FSmooth := W.originalMaxwell_smooth
    Fskew := fun x hx=>(W.originalMaxwell_selfDual x hx).1
    Fdual := fun x hx=>(W.originalMaxwell_selfDual x hx).2
    Fclosed := W.originalMaxwell_closed o orient
    Fcontract := P.2
    fErnst := fun x _=>W.originalErnst_norm a b ψ x
    correctedKilling := fun x _=>W.originalCorrected_recovers_unshiftedKilling a b x
    Einstein := fun x hx=>(W.einsteinMaxwell o orient x hx).1 }

set_option maxHeartbeats 1000000 in
theorem actual_original_rotation_charts_from_normalized_input
    (H : ClassificationInput (M:=M) (S:=S)) :
    ∃ (x₀ : SpaceModel) (p₀ : H.outside) (o : ActualOrientationOn H.outside),
    H.R<‖x₀‖ ∧ p₀.val=H.tailSweep (0,x₀) ∧
    0<o.sign p₀.val (extChartAt STModel p₀.val p₀.val)*
      (Tod4.writtenCoordMatrix (Tod4.originalEndWrittenFrame H p₀.val 0 x₀)).det ∧
    ∃ R>0,∃ C>0,∃ a b ψ : M→ℝ,
      (∀ y∈H.outside,HasMFDerivAt STModel RModel a y (H.F y (H.T y))) ∧
      (∀ y∈H.outside,HasMFDerivAt STModel RModel b y (Tod4.actualOrientedDual o H.g H.F y (H.T y))) ∧
      (∀ y∈H.outside,HasMFDerivAt STModel RModel ψ y (Tod4.actualCorrectedTwistTwo H o a b y (H.T y))) ∧
      (∀ y∈H.outside,∀ t,a (H.flow.eval t y)=a y ∧ b (H.flow.eval t y)=b y ∧ ψ (H.flow.eval t y)=ψ y) ∧
      (∀ x : SpaceModel,max (2*R) (R+1)<‖x‖ →
        ‖a (H.selectedEnd.ι x)‖≤Tod4.originalPotentialPrice C (H.selectedEnd.exponent/2)*‖x‖^(-H.selectedEnd.exponent/2:ℝ) ∧
        ‖b (H.selectedEnd.ι x)‖≤Tod4.originalPotentialPrice C (H.selectedEnd.exponent/2)*‖x‖^(-H.selectedEnd.exponent/2:ℝ)) ∧
      ∀ p : H.outside,∃ W : ActualAffinePhysicalBox H p,
        (∀ x∈W.dom,0<o.sign p.val (W.coordinates x)*(actualChartJacobian W.coordinates x).det) ∧
        ActualOriginalRotationChart W.dom W.metric (W.originalErnst a b ψ) (W.originalPhi a b)
          W.originalMaxwell (W.originalCorrected a b) := by
  obtain ⟨x₀,hx,p₀,hp,o,hOri,R,Rp,C,Cp,a,b,ha,hb,stat,decay⟩ :=
    Tod4.actualOriginalMaxwell_normalized_from_original_input H
  obtain ⟨ψ,hψ,sψ⟩ := Tod4.actualGlobalErnstTwistPrimitive H o a b ha hb
  refine ⟨x₀,p₀,o,hx,hp,hOri,R,Rp,C,Cp,a,b,ψ,ha,hb,hψ,
    (fun y hy t=>⟨(stat y hy t).1,(stat y hy t).2,sψ y hy t⟩),decay,?_⟩
  intro p
  obtain ⟨W⟩ := actual_make_affine_physical_box H p
  obtain ⟨P,ori⟩ := actual_orient_affine_physical_box W o
  exact ⟨P,ori,P.produces_originalRotationChart o ori a b ψ ha hb hψ
    (fun y hy t=>(stat y hy t).1) (fun y hy t=>(stat y hy t).2) sψ⟩

#print axioms ActualAffinePhysicalBox.produces_originalRotationChart
#print axioms actual_original_rotation_charts_from_normalized_input
end
end EMClassification.Tod3.ChartCovariance

