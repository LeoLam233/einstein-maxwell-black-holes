import C30RSeatHorizontalGraphGaugeChart
import C30RSeatHorizontalCoefficientJets
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



/-- The physical normalized Ernst fields are not supplied as independent
matrix-coefficient smoothness assumptions. The same original local
Einstein--Maxwell box reads them smoothly in the original product. -/
theorem c30rGenuineOriginalSourceDataSmooth (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (z:SpaceTimeModel) (hz:c30rInsideSource H p z):ContDiffAt ℝ ∞ (c30rOldData D Q p) z := by
  let r:=c30rSourceRoom D p
  let U: Set SpaceTimeModel:={y | c30rInsideSource H p y}
  have o:=c30rInsideSourceOpen H p
  have sm:ContMDiffOn STModel STModel ∞ r U:=fun x hx=>(c30rSourceRoomSmooth D p x hx).contMDiffWithinAt
  have g:ContDiffAt ℝ ∞ (c30rSourceMetric D p) z:=contDiffAt_pi.mpr (fun i=>contDiffAt_pi.mpr (fun j=>
    (rest_mass_actual_native_spacetime_tensor_smooth_of_actual_tensor r H.g H.g_smooth U o sm i j).contDiffAt (o.mem_nhds hz)))
  have io:r z∈H.outside:=(D.product (_,_)).property
  let q:H.outside:=⟨r z,io⟩
  obtain ⟨W,_,room,_⟩:=Q.local_physical_action q
  let u:=actualAxisRepack.symm (0,W.q)
  have hu:u∈W.dom:=(actual_affineTimeCell_geometry _ _ W.radius_pos).2.2.1
  have me:c30rOriginalBoxRead W u=r z:=congrArg Subtype.val W.center
  obtain ⟨F,fu,fs,_,phys⟩:=c30rGraphProductRereadsActualAffineGauge D p z hz W u hu me
  have ins:F z∈W.dom:=fu.symm ▸ hu
  have phi:ContDiffAt ℝ ∞ ((W.originalPhi Q.a Q.b)∘F) z:=(room.phiSmooth.contDiffAt (W.dom_open.mem_nhds ins)).comp z fs
  have ernst:ContDiffAt ℝ ∞ ((W.originalErnst Q.a Q.b Q.ψ)∘F) z:=(room.ernst.ernstSmooth.contDiffAt (W.dom_open.mem_nhds ins)).comp z fs
  have a:ContDiffAt ℝ ∞ (Q.a∘r) z:=by
    apply (Complex.reCLM.contDiff.contDiffAt.comp z phi).congr_of_eventuallyEq
    filter_upwards [phys] with x hx;exact congrArg Q.a hx.2.symm
  have b:ContDiffAt ℝ ∞ (Q.b∘r) z:=by
    apply (Complex.imCLM.contDiff.contDiffAt.comp z phi).congr_of_eventuallyEq
    filter_upwards [phys] with x hx;exact congrArg Q.b hx.2.symm
  have t:ContDiffAt ℝ ∞ (Q.ψ∘r) z:=by
    apply (Complex.imCLM.contDiff.contDiffAt.comp z ernst).congr_of_eventuallyEq
    filter_upwards [phys] with x hx;exact congrArg Q.ψ hx.2.symm
  exact g.prodMk (a.prodMk (b.prodMk t))

theorem c30rGenuineSharpMetricAndPricesSmooth (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (z:SpaceTimeModel) (hz:c30rInsideSource H p z) (hf:c30rOriginalF H (c30rSourceRoom D p z)<1):
    ContDiffAt ℝ ∞ (c30rGSharpFromOriginal D Q p s) z ∧
    ContDiffAt ℝ ∞ (fun y=>actualPhysicalD H Q.a Q.b Q.ψ s (c30rSourceRoom D p y)) z ∧
    ContDiffAt ℝ ∞ (c30rSourceL D Q p s) z := by
  let a:=c30rOldData D Q p
  let J:=fun x:SpaceTimeModel=>(s,a x)
  let r:=c30rSourceRoom D p
  let g:=c30rSourceMetric D p
  have old:=c30rGenuineOriginalSourceDataSmooth D Q p z hz
  have jsm:ContDiffAt ℝ ∞ J z:=contDiffAt_const.prodMk old
  have src:= (c30rInsideSourceOpen H p).mem_nhds hz
  have gsm:=c30rPhysicalMatrixSmoothInData D Q p z hz hf s hs
  have dsm:ContDiffAt ℝ ∞ c30rDataRealD (J z):=by unfold c30rDataRealD;fun_prop
  have d:ContDiffAt ℝ ∞ (fun y=>actualPhysicalD H Q.a Q.b Q.ψ s (r y)) z:=by
    apply (dsm.comp z jsm).congr_of_eventuallyEq
    filter_upwards [src] with x hx;exact (c30rDataRealDEqualsOriginal D Q p s x hx).symm
  refine ⟨?_,d,?_⟩
  · apply (gsm.comp z jsm).congr_of_eventuallyEq
    filter_upwards [src] with x hx;ext i j;exact (c30rDataSourceMetricEquation D Q p s x hx i j).symm
  · have gg:ContDiffAt ℝ ∞ g z:=old.fst
    have gg0:ContDiffAt ℝ ∞ (fun y=>g y 0 0) z:=contDiffAt_pi.mp (contDiffAt_pi.mp gg 0) 0
    have m(x:SpaceTimeModel)(hx:c30rInsideSource H p x):g x 0 0=H.g (r x) (H.T (r x)) (H.T (r x)):=by
      change H.g (r x) (mfderiv STModel STModel r x (eAxis 0)) (mfderiv STModel STModel r x (eAxis 0))=_
      rw [show mfderiv STModel STModel r x (eAxis 0)=H.T (r x) from c30rSourceClockIsOriginal D p x hx]
    have nz:1+c30rSourceLambda s*g z 0 0≠0:=by
      rw [m z hz];apply ne_of_gt
      have t:0<1-c30rSourceLambda s*(-H.g (r z) (H.T (r z)) (H.T (r z))):=(c30rPhysicalLUniformFloor D Q p z hf).2 s hs |>.1
      linarith only [t]
    have gen:ContDiffAt ℝ ∞ (fun x=>actualPhysicalD H Q.a Q.b Q.ψ s (r x)/(1+c30rSourceLambda s*g x 0 0)) z:=
      d.div (contDiffAt_const.add (contDiffAt_const.mul gg0)) nz
    apply gen.congr_of_eventuallyEq;filter_upwards [src] with x hx
    change _/(1-_*(-H.g (r x) (H.T (r x)) (H.T (r x))))=_/(1+_*g x 0 0);rw [m x hx];ring

#print axioms c30rGenuineOriginalSourceDataSmooth
#print axioms c30rGenuineSharpMetricAndPricesSmooth
end
end EMClassification.Tod4
