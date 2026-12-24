import C30RSeatHorizontalMeasuredRicci
import TOD4_EMSTRESS_MATRIX_COVARIANCE_R2
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



set_option maxRecDepth 8192 in
/-- Both actual Maxwell two-forms in the computed graph coordinates,
alternating on the genuine tangent frame and furnishing every Ricci slot
of that SAME rank metric, not merely sharing the symbols E or B. -/
theorem c30rOriginalSourceRicciContainsItsOwnRegisteredTwoForms
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H)
    (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (z:SpaceTimeModel)
    (hz:c30rInsideSource H p z) (hf:c30rOriginalF H (c30rSourceRoom D p z)<1)
    {q:H.outside} (W:ActualAffinePhysicalBox H q) (l:SpaceTimeModel→V4) (F:SpaceTimeModel→SpaceTimeModel)
    (orient:W.c30rPositive Q) (good:W.c30rPrimitive Q s l)
    (fs:ContDiffAt ℝ ∞ F z) (jac:IsUnit (actualChartJacobian F z).det)
    (time:∀(x:SpaceTimeModel)(t:ℝ),F (x+t • eAxis 0)=F x+t • eAxis 0)
    (phys:∀ᶠ x in 𝓝 z,F x∈W.dom ∧ c30rOriginalBoxRead W (F x)=c30rSourceRoom D p x):
    let t:=Real.arccos s
    let P:=W.c30rMetric Q l t
    let A:=c30rSourceRankField D Q p s (c30rReadOne F l)
    let U:=actualCoordinatePull F (readRealTwo (W.c30rFirst Q l t))
    let V:=actualCoordinatePull F (readRealTwo (W.c30rSecond Q l t))
    (A z).det<0 ∧ (∀i j,U z i j= -U z j i) ∧ (∀i j,V z i j= -V z j i) ∧
      ∀i j,ricci A z i j=2*emStress A U z i j+2*emStress A V z i j := by
  intro t P A U V
  let J:=actualChartJacobian F z
  let u:=readRealTwo (W.c30rFirst Q l t)
  let v:=readRealTwo (W.c30rSecond Q l t)
  have ok:=phys.self_of_nhds
  have eq:=c30rRankGermIsPullOfRegisteredElectrovac D Q p s hs z hz W l F fs time phys
  have eqm:A z=J.transpose*P (F z)*J:=eq.self_of_nhds
  obtain ⟨_,_,_,pd,_⟩:=c30rSamePhysicalRegisterHasSmoothNonsingularMetricRoom W Q s hs l orient good
  let d:=registeredAngleD (W.c30rU Q) t
  have D0:=c30rPhysicalDenominator_interval_floor Q s hs.1 hs.2 _ (c30rPhysicalEndpoint_pos_of_Killing_norm_lt_one Q _ hf)
  have dn:0<actualPhysicalD H Q.a Q.b Q.ψ s (c30rSourceRoom D p z):=(sq_pos_of_pos D0.1).trans_le D0.2.2.1
  have dd:d (F z)=actualPhysicalD H Q.a Q.b Q.ψ s (c30rSourceRoom D p z):=
    (c30rRegisteredDOnPhysicalFiber W Q (F z) ok.1 s hs).trans (congrArg (actualPhysicalD H Q.a Q.b Q.ψ s) ok.2)
  have punit:IsUnit (P (F z)).det:=pd (F z) ⟨ok.1,(show d (F z)≠0 from fun h=>dn.ne' (dd.symm.trans h))⟩
  have room:=W.produces_originalRotationChart Q.o orient Q.a Q.b Q.ψ Q.aDeriv Q.bDeriv Q.twistDeriv Q.aFlow Q.bFlow Q.twistFlow
  have wa(x:SpaceTimeModel)(hx:x∈W.dom):l x 0=1-(registeredAngleDenPoly (W.c30rU Q)).eval x s:=by
    rw [actual_registered_den_poly_eval,W.c30rPhysicalChi_read Q s x hx];exact good.2.1 x hx
  obtain ⟨_,_,_,_,_,field⟩:=actual_classification_c30r_local_action W.dom W.metric
    (W.originalErnst Q.a Q.b Q.ψ) (W.originalPhi Q.a Q.b) W.originalMaxwell (W.originalCorrected Q.a Q.b)
    room (W.originalPhi_stationary Q.a Q.b Q.aFlow Q.bFlow) W.originalMaxwell_stationary s hs.1 hs.2 l good.1 wa good.2.2
  have chi:registeredChiParameter (W.c30rU Q) (F z) s≠0:=by
    intro zero;apply dn.ne';rw [←dd]
    change Complex.normSq (denominator (W.c30rU Q (F z)) ((Real.cos (Real.arccos s):ℝ):ℂ))=0
    rw [Real.cos_arccos (by linarith only [hs.1]) hs.2];change Complex.normSq (registeredChiParameter (W.c30rU Q) (F z) s)=0;rw [zero,map_zero]
  have neg:(P (F z)).det<0:=(field _ ok.1 chi).2.1.1
  have an:(A z).det<0:=by
    rw [eqm,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    have uj:=isUnit_iff_ne_zero.mp jac
    change J.det≠0 at uj;nlinarith only [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero uj) neg]
  have uC:=actualEmStress_covariant P A u U (F z) z J punit (isUnit_iff_ne_zero.mpr an.ne) jac eqm rfl
  have vC:=actualEmStress_covariant P A v V (F z) z J punit (isUnit_iff_ne_zero.mpr an.ne) jac eqm rfl
  have read:=c30rActualRankRicciIsItsRegisteredTwoMaxwellStress D Q p s hs z hz hf W l F orient good fs jac time phys
  change Matrix.of (ricci A z)=J.transpose*((2:ℝ) • (Matrix.of (emStress P u (F z))+Matrix.of (emStress P v (F z))))*J at read
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,←uC,←vC] at read
  have alt:=actual_registered_angle_alternating (W.c30rU Q) (W.originalPhi Q.a Q.b) W.originalMaxwell (W.originalCorrected Q.a Q.b)
    (fun _=>l) t (F z) (room.Fskew _ ok.1) (room.ernst.Hskew _ ok.1)
  have ralt(Z:SpaceTimeModel→Two)(altZ:skew (Z (F z)))(i j:Ix4):
      actualCoordinatePull F (readRealTwo Z) z i j= -(actualCoordinatePull F (readRealTwo Z) z j i):=by
    have za:(readRealTwo Z (F z)).transpose= -(readRealTwo Z (F z)):=by
      ext a b;exact congrArg Complex.re (altZ b a)
    have zp:(J.transpose*(readRealTwo Z (F z))*J).transpose= -(J.transpose*(readRealTwo Z (F z))*J):=by
      simp only [Matrix.transpose_mul,Matrix.transpose_transpose,za,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
    exact congrArg (fun m:R4=>m j i) zp
  refine ⟨an,ralt _ alt.1,ralt _ alt.2,?_⟩;intro i j
  have f:=congrArg (fun m:R4=>m i j) read
  change ricci A z i j=2*(emStress A U z i j+emStress A V z i j) at f
  linarith only [f]

#print axioms c30rOriginalSourceRicciContainsItsOwnRegisteredTwoForms
end
end EMClassification.Tod4


