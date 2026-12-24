import integration_tod3.RestActualNativeSpatialSectionAtlasForm

/-! Each pair of spatial charts uses one common ambient chart only
near the point being compared, not over either full spatial
domain. Exact tensor compatibility and dB=0 therefore include
the cofinal harmonic tail. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]

theorem RestActualNativeSection.form_overlap
    {A : ActualSpatialMetricAtlas Y} {D : Set M} (P : RestActualNativeSection A D)
    (B : MetricField M) (p q x : Y) (hx : x∈(A.chart p).source∩(A.chart q).source) :
    let J := actualSpatialJacobian (A.transition p q) (A.chart p x)
    P.nativeForm B p (A.chart p x)=J.transpose*P.nativeForm B q (A.chart q x)*J := by
  let y := A.chart p x
  let z := A.chart q x
  let s := P.lift ∘ (A.chart p).symm
  let t := P.lift ∘ (A.chart q).symm
  let a := P.lift x
  let e := extChartAt STModel a
  let f := e ∘ s
  let g := e ∘ t
  let F := coordTensor B a
  let T := A.transition p q
  let L := fderiv ℝ T y
  let J := actualSpatialJacobian T y
  have hy : y∈(A.chart p).target := (A.chart p).map_source hx.1
  have hz : z∈(A.chart q).target := (A.chart q).map_source hx.2
  have sy : s y=a := congrArg P.lift ((A.chart p).left_inv hx.1)
  have tz : t z=a := congrArg P.lift ((A.chart q).left_inv hx.2)
  have sC := (P.written p y hy).contMDiffAt ((A.chart p).open_target.mem_nhds hy)
  have tC := (P.written q z hz).contMDiffAt ((A.chart q).open_target.mem_nhds hz)
  have ys : s y∈e.source := sy.symm ▸ mem_extChartAt_source a
  have zt : t z∈e.source := tz.symm ▸ mem_extChartAt_source a
  have en : ContMDiffOn STModel NativeSpaceTimeModel ∞ e e.source := by
    simpa only [e,extChartAt_source] using
      (contMDiffOn_extChartAt : ContMDiffOn STModel NativeSpaceTimeModel ∞
        (extChartAt STModel a) (chartAt SpaceTimeModel a).source)
  have eC : ContMDiffAt STModel NativeSpaceTimeModel ∞ e a :=
    en.contMDiffAt ((isOpen_extChartAt_source a).mem_nhds (mem_extChartAt_source a))
  have fD : DifferentiableAt ℝ f y := by
    have ee : ContMDiffAt STModel NativeSpaceTimeModel ∞ e (s y) := sy.symm ▸ eC
    exact (contMDiffAt_iff_contDiffAt.mp (ee.comp y sC)).differentiableAt (by simp)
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
  have Pz : f y=g z := by unfold f g; rw [Function.comp_apply,Function.comp_apply,sy,tz]
  have dg : HasFDerivAt g (fderiv ℝ g z) (T y) := Tz.symm ▸ gD.hasFDerivAt
  have Jf : fderiv ℝ f y=(fderiv ℝ g z).comp L :=
    ((dg.comp y (A.transitionDiff p q x hx).hasFDerivAt).congr_of_eventuallyEq R).fderiv
  have Jv (i : Ix3) : L (endUnitAxis i)=∑ a : Ix3,J a i • endUnitAxis a := by
    change L (endUnitAxis i)=∑ a : Ix3,actualSpatialTransferMatrix L a i • endUnitAxis a
    simp only [actual_spatial_transfer_axis]
    exact (sum_smul_endUnitAxis (L (endUnitAxis i))).symm
  have E : P.nativeForm B q z=restMassActualSpatialPullTwo g F z := by
    ext i j
    exact rest_mass_actual_native_section_reads_in_any_ambient_chart t B z a tC zt i j
  change P.nativeForm B p y=J.transpose*P.nativeForm B q z*J
  rw [E]
  ext i j
  rw [show P.nativeForm B p y i j=restMassActualSpatialPullTwo f F y i j from
    rest_mass_actual_native_section_reads_in_any_ambient_chart s B y a sC ys i j]
  rw [rest_mass_actual_spatial_pull_two_reads_true_jacobian f F y fD i j,Pz,Jf]
  simp only [ContinuousLinearMap.comp_apply,Jv]
  exact rest_mass_actual_spatial_form_expand_matrix g F z gD J i j

def RestActualNativeSection.closedOrientedForm
    {A : ActualSpatialMetricAtlas Y} {D : Set M}
    (P : RestActualNativeSection A D) (Do : IsOpen D) (B : MetricField M)
    (hB : ∀ a i j,ContDiffOn ℝ ∞ (fun z=>coordTensor B a z i j)
      ((extChartAt STModel a).target ∩ (extChartAt STModel a).symm ⁻¹' D))
    (hClosed : ∀ a z,z∈((extChartAt STModel a).target ∩ (extChartAt STModel a).symm ⁻¹' D)→
      (coordTensor B a z).transpose= -coordTensor B a z ∧ exteriorDerivative (coordTensor B a) z=0)
    (σ : Y→SpaceModel→ℝ)
    (σlocal : ∀ p y,y∈(A.chart p).target→σ p=ᶠ[𝓝 y](fun _=>σ p y))
    (σchange : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      let J := actualSpatialJacobian (A.transition p q) (A.chart p x)
      σ p (A.chart p x)*J.det=σ q (A.chart q x)*|J.det|) :
    RestActualSpatialClosedOrientedTwo A where
  form := P.nativeForm B
  smoothForm := fun p i j y hy=>((P.form_local Do B hB hClosed p y hy).1 i j).contDiffWithinAt
  skew := fun p y hy=>(P.form_local Do B hB hClosed p y hy).2.1
  sign := σ
  signLocal := σlocal
  signChange := σchange
  physicalPull := P.form_overlap B
  closed := fun p y hy=>(P.form_local Do B hB hClosed p y hy).2.2

#print axioms RestActualNativeSection.form_overlap
#print axioms RestActualNativeSection.closedOrientedForm
end
end EMClassification.Tod3.RestHarmonic
