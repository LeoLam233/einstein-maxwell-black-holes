import integration_tod3.RestActualNativeSpatialSectionPull
import integration_tod3.RestActualSpatialSectionPhysicalSign

/-! Transport the augmented section frame between arbitrary old
ambient chart labels at its physical point. The spatial derivative
is the native manifold derivative of the same section. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem rest_mass_actual_native_section_transfer_deriv
    (s : SpaceModel→M) (x : SpaceModel) (a : M)
    (hS : ContMDiffAt NativeSpaceModel STModel ∞ s x)
    (ha : s x∈(extChartAt STModel a).source) :
    fderiv ℝ (extChartAt STModel a ∘ s) x=
      (mfderiv STModel NativeSpaceTimeModel (extChartAt STModel a) (s x)).comp
        (mfderiv NativeSpaceModel STModel s x) := by
  let e := extChartAt STModel a
  have E : ContMDiffOn STModel NativeSpaceTimeModel ∞ e e.source := by
    simpa only [e,extChartAt_source] using
      (contMDiffOn_extChartAt : ContMDiffOn STModel NativeSpaceTimeModel ∞
        (extChartAt STModel a) (chartAt SpaceTimeModel a).source)
  have eD := ((E (s x) ha).contMDiffAt ((isOpen_extChartAt_source a).mem_nhds ha)).mdifferentiableAt (by simp)
  have sD := hS.mdifferentiableAt (by simp)
  have P := (eD.hasMFDerivAt.comp x sD.hasMFDerivAt).mfderiv
  change fderiv ℝ (e ∘ s) x=_
  rw [←mfderiv_eq_fderiv]
  exact P

def restMassActualNativeSectionAmbientFrame (H : ClassificationInput (M:=M) (S:=S))
    (s : SpaceModel→M) (a : M) (x : SpaceModel) : Matrix Ix4 Ix4 ℝ :=
  restMassActualSectionFrame (writtenGenerator H.flow a (extChartAt STModel a (s x)))
    (fderiv ℝ (extChartAt STModel a ∘ s) x)

theorem rest_mass_actual_native_section_frame_changes_ambient
    (H : ClassificationInput (M:=M) (S:=S)) (s : SpaceModel→M) (x : SpaceModel) (a b : M)
    (hS : ContMDiffAt NativeSpaceModel STModel ∞ s x)
    (ha : s x∈(extChartAt STModel a).source) (hb : s x∈(extChartAt STModel b).source) :
    let K := writtenCoordMatrix (actualTransitionJacobian a b (s x))
    K*restMassActualNativeSectionAmbientFrame H s a x=restMassActualNativeSectionAmbientFrame H s b x := by
  let y := s x
  let e := extChartAt STModel a
  let f := extChartAt STModel b
  let K := actualTransitionJacobian a b y
  let W := writtenCoordMatrix K
  let v := writtenGenerator H.flow a (e y)
  let u := writtenGenerator H.flow b (f y)
  let S := fderiv ℝ (e ∘ s) x
  let T := fderiv ℝ (f ∘ s) x
  have left (w : TVec y) :
      K (mfderiv STModel NativeSpaceTimeModel e y w)=mfderiv STModel NativeSpaceTimeModel f y w := by
    have E := actualTransitionJacobian_eval ha hb (mfderiv STModel NativeSpaceTimeModel e y w)
    change K (mfderiv STModel NativeSpaceTimeModel e y w)=
      mfderiv STModel NativeSpaceTimeModel f y
        (mfderiv NativeSpaceTimeModel STModel e.symm (e y) (mfderiv STModel NativeSpaceTimeModel e y w)) at E
    rw [physicalTangent_chart_right_inverse_at_source a y ha w] at E
    exact E
  have em : K v=u := by
    change K (writtenGenerator H.flow a (e y))=writtenGenerator H.flow b (f y)
    rw [writtenGenerator_eq_actual H a _ (e.map_source ha),writtenGenerator_eq_actual H b _ (f.map_source hb),
      e.left_inv ha,f.left_inv hb]
    exact left (H.T y)
  have sp (d : SpaceModel) : K (S d)=T d := by
    unfold S T
    rw [rest_mass_actual_native_section_transfer_deriv s x a hS ha,
      rest_mass_actual_native_section_transfer_deriv s x b hS hb]
    exact left (mfderiv NativeSpaceModel STModel s x d)
  have mul (w : SpaceTimeModel) (i : Ix4) : (∑ j : Ix4,W i j*w j)=K w i := by
    let R := (axisRead i).comp K
    have T := congrArg R (sum_smul_eAxis w)
    simp only [map_sum,map_smul,smul_eq_mul] at T
    change (∑ j : Ix4,w j*K (eAxis j) i)=K w i at T
    exact (Finset.sum_congr rfl (fun j _=>mul_comm (K (eAxis j) i) (w j))).trans T
  change W*restMassActualSectionFrame v S=restMassActualSectionFrame u T
  ext i j
  refine Fin.cases ?_ (fun j=>?_) j
  · change (∑ j : Ix4,W i j*v j)=u i
    rw [mul,em]
  · change (∑ k : Ix4,W i k*S (endUnitAxis j) k)=T (endUnitAxis j) i
    rw [mul,sp]

theorem rest_mass_actual_native_section_induced_sign_independent
    (H : ClassificationInput (M:=M) (S:=S)) (o : ActualOrientationOn H.outside)
    (s : SpaceModel→M) (x : SpaceModel) (a b : M)
    (hS : ContMDiffAt NativeSpaceModel STModel ∞ s x) (out : s x∈H.outside)
    (ha : s x∈(extChartAt STModel a).source) (hb : s x∈(extChartAt STModel b).source) :
    o.sign a (extChartAt STModel a (s x))*restMassActualDetOrientation
      (restMassActualNativeSectionAmbientFrame H s a x).det=
    o.sign b (extChartAt STModel b (s x))*restMassActualDetOrientation
      (restMassActualNativeSectionAmbientFrame H s b x).det := by
  let K := writtenCoordMatrix (actualTransitionJacobian a b (s x))
  let E := restMassActualNativeSectionAmbientFrame H s a x
  let G := restMassActualNativeSectionAmbientFrame H s b x
  let p := o.sign a (extChartAt STModel a (s x))
  let q := o.sign b (extChartAt STModel b (s x))
  have σp : p=1 ∨ p= -1 := o.sign_unit a _ ((extChartAt STModel a).map_source ha)
    (by rw [(extChartAt STModel a).left_inv ha]; exact out)
  have σq : q=1 ∨ q= -1 := o.sign_unit b _ ((extChartAt STModel b).map_source hb)
    (by rw [(extChartAt STModel b).left_inv hb]; exact out)
  have P : 0<p*q*K.det := o.transitions a b (s x) out ha hb
  have K0 : K.det≠0 := by intro Z; rw [Z,mul_zero] at P; exact lt_irrefl _ P
  have B : p*restMassActualDetOrientation K.det=q := by
    unfold restMassActualDetOrientation
    rw [←mul_div_assoc,rest_mass_actual_orientation_cocycle_mul_abs σp σq P,
      mul_div_cancel_right₀ _ (abs_ne_zero.mpr K0)]
  have E' : K.det*E.det=G.det := by
    rw [←Matrix.det_mul,rest_mass_actual_native_section_frame_changes_ambient H s x a b hS ha hb]
  change p*restMassActualDetOrientation E.det=q*restMassActualDetOrientation G.det
  rw [←E',rest_mass_actual_det_orientation_product]
  rw [←B]
  have K1 := rest_mass_actual_det_orientation_squared K0
  calc
    _= p*(restMassActualDetOrientation K.det*restMassActualDetOrientation K.det)*
      restMassActualDetOrientation E.det := by rw [K1,mul_one]
    _=_ := by ring

#print axioms rest_mass_actual_native_section_transfer_deriv
#print axioms rest_mass_actual_native_section_frame_changes_ambient
#print axioms rest_mass_actual_native_section_induced_sign_independent
end
end EMClassification.Tod3.RestHarmonic
