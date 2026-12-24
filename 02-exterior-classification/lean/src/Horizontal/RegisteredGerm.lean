import C30RSeatHorizontalGraphGaugeJets
namespace EMClassification.Tod4
open Set Filter Function Matrix Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S] [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
variable {H : ClassificationInput (M:=M) (S:=S)} {τ:ℝ}


theorem c30rActualSourceRoomOldMetricIsGaugePull (D:RestActualOriginalPhysicalEndReceipt H τ) (p:C30RBase H)
    (x:SpaceTimeModel) (hx:c30rInsideSource H p x) {q:H.outside} (W:ActualAffinePhysicalBox H q) (F:SpaceTimeModel→SpaceTimeModel)
    (d:DifferentiableAt ℝ F x) (dom:F x∈W.dom) (phys:∀ᶠ y in 𝓝 x,c30rOriginalBoxRead W (F y)=c30rSourceRoom D p y):
    c30rSourceMetric D p x=actualCoordinatePull F W.metric x := by
  let E:=extChartAt STModel q.val
  let r:=c30rSourceRoom D p
  let A:=E∘r
  let Z:=coordTensor H.g q.val
  have match₀:=phys.self_of_nhds
  have inE:r x∈E.source:=by
    change c30rSourceRoom D p x∈E.source
    rw [←match₀];exact W.physical (F x) dom
  have src:c30rSourceMetric D p x=actualCoordinatePull A Z x:=rest_mass_actual_native_spacetime_tensor_reads_any_written_ambient r H.g x q.val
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
  change c30rSourceMetric D p x=actualCoordinatePull F (actualCoordinatePull W.coordinates Z) x
  rw [src]
  simp only [actualCoordinatePull,jet,cj,value,Matrix.transpose_mul,Matrix.mul_assoc]

/-- In the original product chart the whole nearby four-dimensional
rank metric obtained from that box's very same primitive is the pullback
of the original registered Einstein--Maxwell metric (all sixteen slots,
not just an agreement of vectors or determinants at the center). -/
theorem c30rRankGermIsPullOfRegisteredElectrovac (D:RestActualOriginalPhysicalEndReceipt H τ) (Q:ActualNormalizedErnstPotentials H)
    (p:C30RBase H) (s:ℝ) (hs:s∈Icc (0:ℝ) 1) (z:SpaceTimeModel) (hz:c30rInsideSource H p z)
    {q:H.outside} (W:ActualAffinePhysicalBox H q) (w₀:SpaceTimeModel→V4) (F:SpaceTimeModel→SpaceTimeModel)
    (fs:ContDiffAt ℝ ∞ F z) (time:∀ (x:SpaceTimeModel) (t:ℝ),F (x+t • eAxis 0)=F x+t • eAxis 0)
    (phys:∀ᶠ x in 𝓝 z,F x∈W.dom ∧ c30rOriginalBoxRead W (F x)=c30rSourceRoom D p x):
    c30rSourceRankField D Q p s (c30rReadOne F w₀)=ᶠ[𝓝 z]actualCoordinatePull F (W.c30rMetric Q w₀ (Real.arccos s)) := by
  have f2:ContDiffAt ℝ 2 F z:=fs.of_le (by norm_num)
  have dif:∀ᶠ x in 𝓝 z,DifferentiableAt ℝ F x:=(f2.eventually (by norm_num)).mono (fun _ a=>a.differentiableAt (by norm_num))
  have gp:∀ᶠ x in 𝓝 z,∀ᶠ y in 𝓝 x,c30rOriginalBoxRead W (F y)=c30rSourceRoom D p y:=eventually_eventually_nhds.mpr (phys.mono (fun _ e=>e.2))
  filter_upwards [(c30rInsideSourceOpen H p).mem_nhds hz,phys,dif,gp] with x h ok dx pp
  let J:=actualChartJacobian F x
  let v:=c30rReadOne F w₀
  have clock:=c30rTimeAffineClockColumn F time x dx
  have old:=c30rActualSourceRoomOldMetricIsGaugePull D p x h W F dx ok.1 pp
  have d:registeredAngleD (W.c30rU Q) (Real.arccos s) (F x)=c30rOriginalActiveD D Q p s x:=
    (c30rRegisteredDOnPhysicalFiber W Q (F x) ok.1 s hs).trans (congrArg (actualPhysicalD H Q.a Q.b Q.ψ s) ok.2)
  change actualRankMetric (c30rSourceMetric D p x) stationTime (v x) (c30rOriginalActiveD D Q p s x)=
    J.transpose*actualRankMetric (W.metric (F x)) stationTime (w₀ (F x)) (registeredAngleD (W.c30rU Q) (Real.arccos s) (F x))*J
  rw [old,d]
  exact c30rRankMetricChartChange J stationTime (v x) (w₀ (F x)) _ _ (c30rReadStationTime F x dx clock) (c30rReadOne_matrix F w₀ x dx)

#print axioms c30rRankGermIsPullOfRegisteredElectrovac
end
end EMClassification.Tod4


