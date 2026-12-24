import integration_tod3.RestActualNativeSpatialSectionAtlas
import integration_tod3.RestActualNativeSectionSignLocal

/-! The signed native Komar book uses the true orientation,
the original Maxwell primitives, and a geometrically transverse
section. No single ambient chart is required over the whole
cofinal spatial end or any compact spatial coordinate window. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000

variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
variable {H : ClassificationInput (M:=M) (S:=S)} {A : ActualSpatialMetricAtlas Y}

theorem RestActualNativeSection.oriented_sign_overlap
    (P : RestActualNativeSection A H.outside) (o : ActualOrientationOn H.outside)
    (p q x : Y) (hx : x∈(A.chart p).source∩(A.chart q).source) :
    let J := actualSpatialJacobian (A.transition p q) (A.chart p x)
    let σ := fun p=>restMassActualNativeSectionPointSign H o (P.lift ∘ (A.chart p).symm)
    σ p (A.chart p x)*J.det=σ q (A.chart q x)*|J.det| := by
  let y := A.chart p x
  let z := A.chart q x
  let s := P.lift ∘ (A.chart p).symm
  let t := P.lift ∘ (A.chart q).symm
  let a := P.lift x
  let e := extChartAt STModel a
  let f := e ∘ s
  let g := e ∘ t
  let T := A.transition p q
  let L := fderiv ℝ T y
  let J := actualSpatialJacobian T y
  let v := writtenGenerator H.flow a (e a)
  let E := restMassActualNativeSectionAmbientFrame H s a y
  let G := restMassActualNativeSectionAmbientFrame H t a z
  let σ := o.sign a (e a)
  have hy : y∈(A.chart p).target := (A.chart p).map_source hx.1
  have hz : z∈(A.chart q).target := (A.chart q).map_source hx.2
  have sy : s y=a := congrArg P.lift ((A.chart p).left_inv hx.1)
  have tz : t z=a := congrArg P.lift ((A.chart q).left_inv hx.2)
  have tC := (P.written q z hz).contMDiffAt ((A.chart q).open_target.mem_nhds hz)
  have zt : t z∈e.source := tz.symm ▸ mem_extChartAt_source a
  have en : ContMDiffOn STModel NativeSpaceTimeModel ∞ e e.source := by
    simpa only [e,extChartAt_source] using
      (contMDiffOn_extChartAt : ContMDiffOn STModel NativeSpaceTimeModel ∞
        (extChartAt STModel a) (chartAt SpaceTimeModel a).source)
  have eC : ContMDiffAt STModel NativeSpaceTimeModel ∞ e a :=
    en.contMDiffAt ((isOpen_extChartAt_source a).mem_nhds (mem_extChartAt_source a))
  have gD : DifferentiableAt ℝ g z := by
    have ee : ContMDiffAt STModel NativeSpaceTimeModel ∞ e (t z) := tz.symm ▸ eC
    exact (contMDiffAt_iff_contDiffAt.mp (ee.comp z tC)).differentiableAt (by simp)
  have R : f=ᶠ[𝓝 y](g ∘ T) := by
    let O := (A.chart p).target ∩ (A.chart p).symm ⁻¹' (A.chart q).source
    have Oopen : IsOpen O := (A.chart p).symm.continuousOn.isOpen_inter_preimage
      (A.chart p).open_target (A.chart q).open_source
    have yy : y∈O := by
      refine ⟨hy,?_⟩
      change (A.chart p).symm (A.chart p x)∈(A.chart q).source
      rw [(A.chart p).left_inv hx.1]
      exact hx.2
    filter_upwards [Oopen.mem_nhds yy] with u hu
    change e (P.lift ((A.chart p).symm u))=
      e (P.lift ((A.chart q).symm (A.chart q ((A.chart p).symm u))))
    rw [(A.chart q).left_inv hu.2]
  have Tz : T y=z := A.transition_reads hx.1
  have dg : HasFDerivAt g (fderiv ℝ g z) (T y) := Tz.symm ▸ gD.hasFDerivAt
  have Jf : fderiv ℝ f y=(fderiv ℝ g z).comp L :=
    ((dg.comp y (A.transitionDiff p q x hx).hasFDerivAt).congr_of_eventuallyEq R).fderiv
  have Jv (i : Ix3) : L (endUnitAxis i)=∑ a : Ix3,J a i • endUnitAxis a := by
    change L (endUnitAxis i)=∑ a : Ix3,actualSpatialTransferMatrix L a i • endUnitAxis a
    simp only [actual_spatial_transfer_axis]
    exact (sum_smul_endUnitAxis (L (endUnitAxis i))).symm
  have Ep : E=restMassActualSectionFrame v (fderiv ℝ f y) := by
    unfold E restMassActualNativeSectionAmbientFrame v
    rw [sy]
  have Gq : G=restMassActualSectionFrame v (fderiv ℝ g z) := by
    unfold G restMassActualNativeSectionAmbientFrame v
    rw [tz]
  have I (w : SpaceTimeModel) (i : Ix4) :
      (∑ b : Ix4,(1:Matrix Ix4 Ix4 ℝ) i b*w b)=w i :=
    congrFun (Matrix.one_mulVec (fun j : Ix4=>w j)) i
  have F : (1:Matrix Ix4 Ix4 ℝ)*E=G*restMassActualSpatialBlockExtended J := by
    rw [Ep,Gq]
    apply rest_mass_actual_section_frame_transition 1 J v v (fderiv ℝ f y) (fderiv ℝ g z)
    · intro i
      exact I v i
    · intro i k
      rw [I,Jf,ContinuousLinearMap.comp_apply,Jv]
      let B := (axisRead i).comp (fderiv ℝ g z)
      change B (∑ j : Ix3,J j k • endUnitAxis j)=∑ j : Ix3,B (endUnitAxis j)*J j k
      rw [map_sum]
      exact Finset.sum_congr rfl (fun j _=>by rw [map_smul,smul_eq_mul,mul_comm])
  have j0 : J.det≠0 := by
    intro no
    have T := A.metricTransition p q x hx
    change A.metric p y=J.transpose*A.metric q (A.transition p q y)*J at T
    have E := congrArg Matrix.det T
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,no,zero_mul,zero_mul] at E
    exact (A.metricPositive p y hy).ne' E
  have S : restMassActualNativeSectionPointSign H o s y=σ*restMassActualDetOrientation E.det := by
    unfold restMassActualNativeSectionPointSign E σ
    rw [sy]
  have Q : restMassActualNativeSectionPointSign H o t z=σ*restMassActualDetOrientation G.det := by
    have Eq := rest_mass_actual_native_section_induced_sign_independent H o t z (t z) a tC
      (P.image (mem_univ _)) (mem_extChartAt_source _) zt
    change restMassActualNativeSectionPointSign H o t z=
      o.sign a (e (t z))*restMassActualDetOrientation G.det at Eq
    rw [tz] at Eq
    exact Eq
  change restMassActualNativeSectionPointSign H o s y*J.det=
    restMassActualNativeSectionPointSign H o t z*|J.det|
  rw [S,Q]
  exact rest_mass_actual_spatial_sign_change_from_same_stationary_column 1 E G J F σ σ
    (by simp) (by simp) j0

def RestActualNativeSection.originalCorrectedKomarBook
    (P : RestActualNativeSection A H.outside) (o : ActualOrientationOn H.outside) (a b : M→ℝ)
    (ha : ∀ y∈H.outside,HasMFDerivAt STModel RModel a y (H.F y (H.T y)))
    (hb : ∀ y∈H.outside,HasMFDerivAt STModel RModel b y (actualOrientedDual o H.g H.F y (H.T y)))
    (rank : ∀ p y,y∈(A.chart p).target→
      let s := P.lift ∘ (A.chart p).symm
      (restMassActualNativeSectionAmbientFrame H s (s y) y).det≠0) :
    RestActualSpatialClosedOrientedTwo A := by
  let B := actualCorrectedTwistTwo H o a b
  let σ := fun p=>restMassActualNativeSectionPointSign H o (P.lift ∘ (A.chart p).symm)
  have hb' (p : M) := rest_mass_actual_original_corrected_Komar_two_native H o a b ha hb p
  exact P.closedOrientedForm H.actualOutside_isOpen B (fun p=>(hb' p).1) (fun p=>(hb' p).2) σ
    (fun p y hy=>rest_mass_actual_native_section_point_sign_local H o _ _ (A.chart p).open_target
      (P.written p) (fun _ _=>P.image (mem_univ _)) y hy (rank p y hy))
    (P.oriented_sign_overlap o)

#print axioms RestActualNativeSection.oriented_sign_overlap
#print axioms RestActualNativeSection.originalCorrectedKomarBook
end
end EMClassification.Tod3.RestHarmonic
