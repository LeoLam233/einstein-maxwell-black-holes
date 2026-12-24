import C30RSeatHorizontalRankDivergence
import C30RSeatHorizontalRegisteredGerm
import C30RSeatHorizontalPhysicalCurvature
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}



def c30rReadPhysicalTwo (D:RestActualOriginalPhysicalEndReceipt H τ) (p:C30RBase H) (B:MetricField M):Cov2:=
  fun x=>Matrix.of (fun i j=>B (c30rSourceRoom D p x) (mfderiv STModel STModel (c30rSourceRoom D p) x (eAxis i))
    (mfderiv STModel STModel (c30rSourceRoom D p) x (eAxis j)))

theorem c30rActualSourceRoomTensorIsGaugePull (D:RestActualOriginalPhysicalEndReceipt H τ) (p:C30RBase H) (B:MetricField M)
    (x:SpaceTimeModel) (hx:c30rInsideSource H p x) {q:H.outside} (W:ActualAffinePhysicalBox H q) (F:SpaceTimeModel→SpaceTimeModel)
    (d:DifferentiableAt ℝ F x) (dom:F x∈W.dom) (phys:∀ᶠ y in 𝓝 x,c30rOriginalBoxRead W (F y)=c30rSourceRoom D p y):
    c30rReadPhysicalTwo D p B x=actualCoordinatePull F (W.pullOriginal B) x := by
  let E:=extChartAt STModel q.val
  let r:=c30rSourceRoom D p
  let A:=E∘r
  let Z:=coordTensor B q.val
  have match₀:=phys.self_of_nhds
  have inE:r x∈E.source:=by
    change c30rSourceRoom D p x∈E.source
    rw [←match₀];exact W.physical (F x) dom
  have src:c30rReadPhysicalTwo D p B x=actualCoordinatePull A Z x:=rest_mass_actual_native_spacetime_tensor_reads_any_written_ambient r B x q.val
    (c30rSourceRoomSmooth D p x hx) inE
  have same:A=ᶠ[𝓝 x]W.coordinates∘F:=phys.mono (fun y e=>congrArg E e.symm)
  have jet:actualChartJacobian A x=actualChartJacobian (W.coordinates∘F) x:=by
    ext i j
    have ev:(fun y=>A y i)=ᶠ[𝓝 x](fun y=>(W.coordinates∘F) y i):=same.mono (fun y h=>congrArg (fun a:SpaceTimeModel=>a i) h)
    exact DFunLike.congr_fun ev.fderiv_eq _
  have cj:=actual_chartJacobian_comp W.coordinates F x
    (((W.coordinates_smooth (F x) dom).contDiffAt (W.dom_open.mem_nhds dom)).differentiableAt (by simp)) d
  change actualChartJacobian (W.coordinates∘F) x=actualChartJacobian W.coordinates (F x)*actualChartJacobian F x at cj
  have value:A x=W.coordinates (F x):=same.self_of_nhds
  change c30rReadPhysicalTwo D p B x=actualCoordinatePull F (actualCoordinatePull W.coordinates Z) x
  rw [src]
  simp only [actualCoordinatePull,jet,cj,value,Matrix.transpose_mul,Matrix.mul_assoc]


theorem c30rSourceTruePrimitivePaysItsOwnFourCurl
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H)
    (s:ℝ) (z:SpaceTimeModel) (hz:c30rInsideSource H p z) {q:H.outside} (W:ActualAffinePhysicalBox H q)
    (l:SpaceTimeModel→V4) (F:SpaceTimeModel→SpaceTimeModel) (orient:W.c30rPositive Q) (good:W.c30rPrimitive Q s l)
    (fs:ContDiffAt ℝ 2 F z) (phys:∀ᶠ x in 𝓝 z,F x∈W.dom ∧ c30rOriginalBoxRead W (F x)=c30rSourceRoom D p x):
    writtenZetaExterior (c30rReadOne F l) z=c30rReadPhysicalTwo D p (actualPhysicalTheta H Q.o Q.a Q.b Q.ψ s) z := by
  let Θ:=actualPhysicalTheta H Q.o Q.a Q.b Q.ψ s
  let a:=fun x=>c30rGaugeOne (l x)
  have center:=phys.self_of_nhds
  have ac:ContDiffOn ℝ ∞ a W.dom:=by unfold a c30rGaugeOne;exact ContDiffOn.sum (fun i _=>(good.1 i).smul contDiffOn_const)
  have ad:DifferentiableAt ℝ a (F z):=((ac _ center.1).contDiffAt (W.dom_open.mem_nhds center.1)).differentiableAt (by simp)
  have N:(fun y i=>a y (eAxis i))=l:=by funext y i;exact c30rGaugeOne_axis _ i
  have registered:writtenZetaExterior l (F z)=W.pullOriginal Θ (F z):=by ext i j;exact W.c30rPrimitive_read Q orient s l good (F z) center.1 i j
  have pull:=c30rActualSourceRoomTensorIsGaugePull D p Θ z hz W F (fs.differentiableAt (by norm_num)) center.1 (phys.mono (fun _ h=>h.2))
  rw [pull,←actual_coordinatePull_point_congr _ _ F z registered]
  ext i j
  have natural:=actual_exterior_covector_chart_pull a F z fs ad i j
  rw [N] at natural;exact natural

/-- Pulling the *selected same-room* primitive to the actual three-
dimensional graph, its curl is exactly iota*Theta from the original H;
the extraneous height Hessian cancels by genuine pullback naturality. -/
theorem c30rActualPrimitiveOnHeightHasTheOriginalSpatialCurl
    (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H) (p:C30RBase H)
    (s:ℝ) (w:SpaceModel→ℝ) (b:SpaceModel) (wd:ContDiffAt ℝ 2 w b) (hz:c30rInsideSource H p (c30rHeightPoint w b))
    {q:H.outside} (W:ActualAffinePhysicalBox H q) (l:SpaceTimeModel→V4) (F:SpaceTimeModel→SpaceTimeModel)
    (orient:W.c30rPositive Q) (good:W.c30rPrimitive Q s l) (fs:ContDiffAt ℝ 2 F (c30rHeightPoint w b))
    (phys:∀ᶠ x in 𝓝 (c30rHeightPoint w b),F x∈W.dom ∧ c30rOriginalBoxRead W (F x)=c30rSourceRoom D p x)
    (i j:Ix3):
    let S:=mfderiv CutModel STModel (c30rLocalGraphInSpacetime D p w) b
    let a:=fun x=>c30rGaugeOne (c30rReadOne F l x)
    sectionExteriorAt (sectionPullOne (c30rHeightPoint w) a) b (endUnitAxis i) (endUnitAxis j)=
      actualPhysicalTheta H Q.o Q.a Q.b Q.ψ s (c30rLocalGraphInSpacetime D p w b) (S (endUnitAxis i)) (S (endUnitAxis j)) := by
  intro S a
  let θ:=actualPhysicalTheta H Q.o Q.a Q.b Q.ψ s
  let I:=c30rHeightPoint w
  let z:=I b
  let U:=fun k=>fderiv ℝ I b (endUnitAxis k)
  let J:SpaceTimeModel→L[ℝ]TVec (c30rSourceRoom D p z):=mfderiv STModel STModel (c30rSourceRoom D p) z
  let v:=c30rReadOne F l
  have js:ContDiffAt ℝ 2 I b:=actualAxisRepack.symm.contDiff.contDiffAt.comp b (wd.prodMk contDiffAt_id)
  have ls (k:Ix4):DifferentiableAt ℝ (fun y=>l y k) (F z):=((good.1 k _ phys.self_of_nhds.1).contDiffAt (W.dom_open.mem_nhds phys.self_of_nhds.1)).differentiableAt (by simp)
  have ad:DifferentiableAt ℝ a z:=by
    unfold a c30rGaugeOne
    apply DifferentiableAt.fun_sum;intro k hk
    exact (c30rChartPullOneIsDifferentiable F l z fs ls k).smul (differentiableAt_const _)
  have ae:(fun y k=>a y (eAxis k))=v:=by funext y k;exact c30rGaugeOne_axis _ k
  have ext:=actual_exterior_covector_chartB a z ad (U i) (U j)
  have m:writtenZetaExterior v z=c30rReadPhysicalTwo D p θ z:=c30rSourceTruePrimitivePaysItsOwnFourCurl D Q p s z hz W l F orient good fs phys
  have B:chartB (writtenZetaExterior v) z=chartB (c30rReadPhysicalTwo D p θ) z:=by simp only [chartB,m]
  rw [ae,B] at ext
  have row:=c30rNativeTensorFromActualChartRows θ (c30rReadPhysicalTwo D p θ) (c30rSourceRoom D p) z (fun _ _=>rfl) (U i) (U j)
  have col (k:Ix3):S (endUnitAxis k)=J (U k):=by
    rw [c30rTrueNativeGraphColumn D p w b (wd.differentiableAt (by norm_num)) hz]
    exact congrArg J (c30rTrueTangentColumnOfHeight w b (wd.differentiableAt (by norm_num)) k).symm
  rw [sectionExteriorOne_pull I a b _ _ js ad]
  exact ext.symm.trans (row.trans (congrArg₂ (fun u v=>θ (c30rSourceRoom D p z) u v) (col i).symm (col j).symm))

#print axioms c30rActualPrimitiveOnHeightHasTheOriginalSpatialCurl
end
end EMClassification.Tod4

