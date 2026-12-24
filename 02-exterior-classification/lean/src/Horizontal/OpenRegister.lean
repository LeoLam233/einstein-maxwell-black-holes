import C30RSeatHorizontalGraphGaugeChart
import C30RSeatHorizontalTrueCoefficients
import integration_tod3.StationaryActualCoordinateRicci
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



/-- A mere pointwise smooth germ does not assert a common open C∞
domain. Here the exact original box-reading equation supplies one:
at each nearby event the same chart change is the genuine inverse
of the smooth, nonsingular physical affine coordinates. -/
theorem c30rActualRereadingHasOpenSmoothJacobianRoom (D:RestActualOriginalPhysicalEndReceipt H τ) (p:C30RBase H)
    (z:SpaceTimeModel) (hz:c30rInsideSource H p z) {q:H.outside} (W:ActualAffinePhysicalBox H q)
    (F:SpaceTimeModel→SpaceTimeModel) (fs:ContDiffAt ℝ ∞ F z) (jac:IsUnit (actualChartJacobian F z).det)
    (phys:∀ᶠ x in 𝓝 z,F x∈W.dom ∧ c30rOriginalBoxRead W (F x)=c30rSourceRoom D p x):
    ∃ V:Set SpaceTimeModel,IsOpen V ∧ z∈V ∧ ContDiffOn ℝ ∞ F V ∧ MapsTo F V W.dom ∧
      (∀y∈V,IsUnit (actualChartJacobian F y).det) ∧ ∀y∈V,c30rOriginalBoxRead W (F y)=c30rSourceRoom D p y := by
  let e:=extChartAt STModel q.val
  let g:=W.coordinates
  let r:=c30rSourceRoom D p
  have fc:∀ᶠ y in 𝓝 z,ContinuousAt F y:=((fs.of_le (m:=1) (by norm_num)).eventually (by norm_num)).mono (fun _ c=>c.continuousAt)
  have all:∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ F y:=by
    filter_upwards [fc,(c30rInsideSourceOpen H p).mem_nhds hz,phys,eventually_eventually_nhds.mpr phys] with y fy hy py pys
    have uv:F y∈W.dom:=py.1
    have hphys:r y∈(extChartAt STModel q.val).source:=by
      change c30rSourceRoom D p y ∈ (extChartAt STModel q.val).source;rw [←py.2];exact W.physical (F y) uv
    have hnat:r y∈(chartAt SpaceTimeModel q.val).source:=by simpa only [extChartAt_source] using hphys
    have as:ContDiffAt ℝ ∞ (e∘r) y:=contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt' hnat).comp y (c30rSourceRoomSmooth D p y hy))
    have gc:ContDiffAt ℝ ∞ g (F y):=(W.coordinates_smooth _ uv).contDiffAt (W.dom_open.mem_nhds uv)
    have dg:=gc.differentiableAt (by simp : (∞:ℕ∞ω)≠0)
    let J:SpaceTimeModel≃L[ℝ]SpaceTimeModel:=(LinearEquiv.ofBijective (fderiv ℝ g (F y)).toLinearMap
      (c30rChartJetBijection g (F y) dg (W.unit _ uv))).toContinuousLinearEquiv
    have dj:HasFDerivAt g J.toContinuousLinearMap (F y):=dg.hasFDerivAt
    let K:=gc.toOpenPartialHomeomorph g dj (by simp)
    have k:F y∈K.source:=gc.mem_toOpenPartialHomeomorph_source dj (by simp)
    have inv:ContDiffAt ℝ ∞ K.symm (g (F y)):=gc.to_localInverse dj (by simp)
    have iy:g (F y)=e (r y):=congrArg e py.2
    rw [iy] at inv
    apply (inv.comp y as).congr_of_eventuallyEq
    filter_upwards [pys,fy.eventually (K.open_source.mem_nhds k)] with x ax kx
    change F x=K.symm (e (r x));rw [←show g (F x)=e (r x) from congrArg e ax.2];exact (K.left_inv kx).symm
  let U:Set SpaceTimeModel:={y|ContDiffAt ℝ ∞ F y ∧ (F y∈W.dom ∧ c30rOriginalBoxRead W (F y)=r y)}
  obtain ⟨V,inc,op,vz⟩:=mem_nhds_iff.mp (show U∈𝓝 z from all.and phys)
  have sm:ContDiffOn ℝ ∞ F V:=fun x hx=>(inc hx).1.contDiffWithinAt
  let Df:=fun x=>(actualChartJacobian F x).det
  have det:ContDiffOn ℝ ∞ Df V:=actualMatrix_det_contDiffOn V (actualChartJacobian F) (actual_chartJacobian_smoothOn F V op sm)
  have jn:∀ᶠ x in 𝓝 z,IsUnit (Df x):=((det.contDiffAt (op.mem_nhds vz)).continuousAt.eventually_ne (isUnit_iff_ne_zero.mp jac)).mono (fun _ d=>isUnit_iff_ne_zero.mpr d)
  obtain ⟨V',sub,op',vz'⟩:=mem_nhds_iff.mp (show (V∩{x|IsUnit (Df x)})∈𝓝 z from inter_mem (op.mem_nhds vz) jn)
  refine ⟨V',op',vz',sm.mono (fun _ x=>(sub x).1),fun x hx=>(inc (sub hx).1).2.1,fun x hx=>(sub hx).2,fun x hx=>(inc (sub hx).1).2.2⟩

#print axioms c30rActualRereadingHasOpenSmoothJacobianRoom
end
end EMClassification.Tod4

