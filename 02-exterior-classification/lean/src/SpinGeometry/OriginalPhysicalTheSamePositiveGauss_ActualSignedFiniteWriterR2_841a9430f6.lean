import C30RSeatSpin.OriginalPhysicalEachCenteredGaussChartReadsTheOriginalFiniteFieldsFromTheActualSignedPositiveWriter
import C30RSeatSpin.OriginalPhysicalTheActualFiniteCrossingAndItsLiteralPositiveGaussChartsAreCompatibleThroughOnePhysicalSectionR2
import C30RSeatSpin.OriginalPhysicalTheLiteralPositiveDoubleChartsTransferTheirOwnMarkedGaussHandAndSameCoframesR3
import TOD2_FORWARD_KN_ACTUAL_RAISING_THE_ORIGINAL_STATIONARY_COVECTOR_AND_CONTRACTING_THE_REAL_HORIZONTAL_CURVATURE_ON_THE_SAME_SECTION_GIVES_ONE_IN_H3A111CA9C7_M98

/-! The inward seed's centered readings come from the positive half
of the *same* measured double. The unsigned spatial shift is raised
twice with the original native Gram. The electric density uses the
Spin coframe's original orientation at that native center. -/
namespace EMClassification.Tod3.SpinEnd.C30RSeatSpin
open Set Filter Function Matrix Tod4 SpinClifford RestHarmonic Recovery ChartCovariance
open EMClassification.Tod3.C30RSeatFlux
open scoped Topology ContDiff Manifold Matrix
noncomputable section
set_option autoImplicit false

variable {M Q X : Type*} [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace X]
  [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
  [ChartedSpace SpaceModel Q] [IsManifold CutModel ∞ Q]
  {A : ActualSpatialMetricAtlas X} {D : Set M}

set_option maxRecDepth 6500 in
theorem the_same_open_half_Gauss_fields_supply_the_native_centered_inward_seed_registration_without_any_separate_measured_currents
    (U : Set X) (uo : IsOpen U) [Nonempty U] (e : U≃ₜ Q)
    (C : ActualSpatialMetricAtlas Q) (P : RestActualNativeSection C D)
    (chart : ∀p : U,A.chart p.val=actualSpinOriginalChartInThePositiveHalf U uo e C p)
    (gram : ∀p : U,A.metric p.val=C.metric (e p))
    (t mark : Q→ℝ) (hand : X→ℝ) (markRead : ∀u : U,hand u.val=mark (e u))
    (E Z : RestActualSpatialDivergenceField C)
    (β Ω : MetricField M) (b : (x:M)→TVec x→L[ℝ]ℝ)
    (electric : ∀q i,E.vector q (C.chart q q) i=mark q*
      restActualSpatialCyclicDensity (P.nativeForm β q (C.chart q q)) i/actualHorizontalChartDensity (C.metric q) (C.chart q q))
    (rotation : Z.vector=knActualPhysicalRaisedSectionCurvatureOnShift P Ω b)
    (cf : ∀q,ContMDiffOn CutModel NativeSpaceModel ∞ (C.chart q) (C.chart q).source)
    (cb : ∀q,ContMDiffOn NativeSpaceModel CutModel ∞ (C.chart q).symm (C.chart q).target)
    (p : X) (W : Set SpaceModel) (T₀ : SpaceModel→ℝ) (B Γ : SpatialCov2) (s : SpaceModel→Tangent) :
    let C' := A.restrictOpen U uo
    let I := ActualSpatialMetricAtlas.restrictOpenInclusion U uo
    let k := (e.symm.toOpenPartialHomeomorph.trans I).trans (A.chart p)
    let Φ := P.lift ∘ k.symm
    let E' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C chart gram E
    let Z' := actualSpinTheSamePhysicalOriginalCurrentInTheTrueDoubleHalf e C chart gram Z
    let T := actualSpinThresholdFromItsOneOriginalGaussBook e t
    ContMDiffOn CutModel NativeSpaceModel ∞ k k.source →
    ContMDiffOn NativeSpaceModel CutModel ∞ k.symm k.target →
    (∀z∈W∩k.target,T₀ z=t (k.symm z) ∧
      restMassActualNativeSpatialSectionPull Φ β z=B z ∧
      restMassActualNativeSpatialSectionPull Φ Ω z=Γ z ∧
      (fun i : Ix3=>b (Φ z) (mfderiv NativeSpaceModel STModel Φ z (endUnitAxis i)))=s z) →
    (∀x∉U,T x=0) ∧
    ∀u : U,u.val∈(A.chart p).source→A.chart p u.val∈W→
      let y := A.chart u.val u.val
      let z := A.chart p u.val
      let L := actualSpatialJacobian (A.transition u.val p) y
      let h := C'.metric u y
      T₀ z=T u.val ∧
      (∀i,E'.vector u y i=hand u.val*restActualSpatialCyclicDensity (L.transpose*B z*L) i/
        actualHorizontalChartDensity (C'.metric u) y) ∧
      (Z'.vector u y).ofLp=h⁻¹ *ᵥ ((L.transpose*Γ z*L) *ᵥ (h⁻¹ *ᵥ (L.transpose *ᵥ s z))) := by
  classical
  intro C' I k Φ E' Z' T kf kb localRead
  have isrc : I.source=univ := uo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source _
  have iv (u : U) : I u=u.val := ActualSpatialMetricAtlas.restrictOpenInclusion_apply U uo u
  refine ⟨fun x hx=>by simp [T,actualSpinThresholdFromItsOneOriginalGaussBook,hx],?_⟩
  intro u up uw y z L h
  let q := e u
  let c := C.chart q
  let a := c q
  have ay : y=a :=
    (A.restrictOpenChart_apply U uo u u).symm.trans
      ((actual_spin_the_restricted_positive_chart_and_its_inverse_are_exactly_the_original_written_chart e C chart).1 u u)
  have hp : q∈k.source := by
    change q∈((e.symm.toOpenPartialHomeomorph.trans I).trans (A.chart p)).source
    rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.trans_source,
      Homeomorph.toOpenPartialHomeomorph_source,isrc,preimage_univ,inter_univ,univ_inter]
    change I (e.symm q)∈(A.chart p).source
    rw [show e.symm q=u from e.symm_apply_apply u,iv u]
    exact up
  have kz : k q=z := by
    change A.chart p (I (e.symm q))=_
    rw [show e.symm q=u from e.symm_apply_apply u,iv u]
  have f : k ∘ c.symm=A.transition u.val p := by
    funext w
    change A.chart p (I (e.symm (c.symm w)))=A.chart p ((A.chart u.val).symm w)
    rw [chart u] <;> rfl
  have gy : h=C.metric q a := by
    change A.metric u.val y=C.metric q a
    rw [gram u,ay]
  have dens : actualHorizontalChartDensity (C'.metric u) y=actualHorizontalChartDensity (C.metric q) a := by
    change Real.sqrt h.det=Real.sqrt (C.metric q a).det
    rw [gy]
  obtain ⟨tt,bb,rr,ss⟩ := localRead z ⟨uw,kz ▸ k.map_source hp⟩
  obtain ⟨forms,cov⟩ := the_original_receiving_Gauss_form_and_shift_are_in_the_true_inverse_direction_the_same_finite_positive_physical_fields
    P k q q hp (C.memSource q) kf kb (cf q) (cb q)
  have regB : P.nativeForm β q a=L.transpose*B z*L := by
    have hh := forms β
    change P.nativeForm β q a=
      (actualSpatialJacobian (k∘c.symm) a).transpose*
        restMassActualNativeSpatialSectionPull Φ β (k q)*actualSpatialJacobian (k∘c.symm) a at hh
    rw [f,kz,bb] at hh
    have j : actualSpatialJacobian (A.transition u.val p) a=L := by change _=actualSpatialJacobian (A.transition u.val p) y;rw [ay]
    rw [j] at hh
    exact hh
  have regΩ : P.nativeForm Ω q a=L.transpose*Γ z*L := by
    have hh := forms Ω
    change P.nativeForm Ω q a=
      (actualSpatialJacobian (k∘c.symm) a).transpose*
        restMassActualNativeSpatialSectionPull Φ Ω (k q)*actualSpatialJacobian (k∘c.symm) a at hh
    rw [f,kz,rr] at hh
    have j : actualSpatialJacobian (A.transition u.val p) a=L := by change _=actualSpatialJacobian (A.transition u.val p) y;rw [ay]
    rw [j] at hh
    exact hh
  have regb : knActualNativeSectionOneForm P b q a=L.transpose *ᵥ s z := by
    have hh := cov b
    change knActualNativeSectionOneForm P b q a=(actualSpatialJacobian (k∘c.symm) a).transpose *ᵥ
      (fun i : Ix3=>b (Φ (k q)) (mfderiv NativeSpaceModel STModel Φ (k q) (endUnitAxis i))) at hh
    rw [f,kz,ss] at hh
    have j : actualSpatialJacobian (A.transition u.val p) a=L := by change _=actualSpatialJacobian (A.transition u.val p) y;rw [ay]
    rw [j] at hh
    exact hh
  refine ⟨?_,?_,?_⟩
  · rw [tt,←kz,k.left_inv hp]
    simp [T,actualSpinThresholdFromItsOneOriginalGaussBook,u.property,q]
  · intro i
    calc
      E'.vector u y i=E.vector q a i := by change E.vector q y i=_;rw [ay]
      _=_ := by rw [electric q i,regB,←dens,markRead u]
  · calc
      (Z'.vector u y).ofLp=(Z.vector q a).ofLp := by change (Z.vector q y).ofLp=_;rw [ay]
      _=_ := by
        rw [rotation]
        change (C.metric q a)⁻¹ *ᵥ (P.nativeForm Ω q a *ᵥ
          ((C.metric q a)⁻¹ *ᵥ knActualNativeSectionOneForm P b q a))=_
        rw [regΩ,regb,gy]

#print axioms the_same_open_half_Gauss_fields_supply_the_native_centered_inward_seed_registration_without_any_separate_measured_currents
end
end EMClassification.Tod3.SpinEnd.C30RSeatSpin
