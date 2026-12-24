import C30RTod5TheActualCurrentSharpSolutionHasItsOwnSmoothCartesianHeightPressureAndUnweightedTestInsideTheIndependentOldReferenceMeasure
import C30RTod5TheWholeTrueCartesianOldAnnulusWithItsFastOriginalShiftPaysTheHeightWithoutAnySeparateIntegrabilityOrPressureFloorR4

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix MeasureTheory Metric
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section
set_option autoImplicit false

variable {X:Type*}[TopologicalSpace X][ChartedSpace SpaceModel X][IsManifold CutModel ∞ X]
 [T2Space X][CompactSpace X][PreconnectedSpace X][SecondCountableTopology X][Nonempty X]
 [MeasurableSpace X][BorelSpace X]

set_option maxHeartbeats 0 in
/-- The two genuine outer pages of one physical deformed filling have a
single harmonic height with the actual weak flux. Once the common
Cartesian metric of those pages is identified, the uniform bound
does not inspect a particular installation or rebase its physical
time normalization. -/
theorem c30rTod5_the_same_deformed_outer_graph_and_its_original_reference_volume_pay_the_uniform_physical_cartesian_height
    (A:ActualSpatialMetricAtlas X)[IsFiniteMeasure A.volume]
    (F:ActualFillingNativeADMAtlas A)(s:ℝ)(u v:X→ℝ)
    (U:ContMDiff CutModel RModel ∞ u)(V:ContMDiff CutModel RModel ∞ v)
    (he:∀x,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart x).symm (A.chart x).target)
    (P:F.pressureAdmissible s u)(zero:actualFillingCompactADMPhysicalResidual A F s u=0)
    (e:Bool→OpenPartialHomeomorph X SpaceModel)(base:X)(R R₀ B:ℝ)(Rp:0<R)(r₀:1<R₀)(Bp:0<B)
    (O K:Set SpaceModel)(Oo:IsOpen O)(Kc:IsCompact K)
    (w:SpaceModel→ℝ)(wc:Continuous w)(G:Cov2)(z:SpaceModel→SpaceTimeModel)
    (S:Bool→Set X)(ms:∀b,MeasurableSet (S b))(sub:∀b,S b⊆(e b).source)
    (apart:Disjoint (S true) (S false))(target:∀b,(e b).target=O)
    (hread:∀b x,x∈(e b).source→u∘(e b).symm=ᶠ[𝓝 (e b x)] w)
    (rim:∀y,‖y‖=R₀→|w y|≤B)(localize:∀x,|v x|≤B ∨ v=ᶠ[𝓝 x] u)
    (copy:∀b x,x∈S b→v x=u x)
    (gS:∀y∈O,(G (z y)).transpose=G (z y))(gD:∀y∈O,(G (z y)).det<0)
    (gC:∀i j,ContDiffOn ℝ ∞ (fun y=>G (z y) i j) O)
    (ref:Bool→SpaceModel→Matrix Ix3 Ix3 ℝ)(refC:∀b,ContinuousOn (ref b) (e b).target)
    (physical:∀b p x,x∈(e b).source→x∈(A.chart p).source→
      let y:=(A.chart p) x
      let H:=F.metricAt s p (actualFillingNativeADMRead p y)
      let f:=A.chart p∘(e b).symm
      let J:=actualSpatialTransferMatrix (fderiv ℝ f (e b x))
      let E:=actualFillingStationaryBlock J
      H.det<0 ∧ H.transpose=H ∧ ref b (e b x)=actualNativeSpatialMetricPull (A.metric p) f (e b x) ∧
        ContDiffAt ℝ ∞ f (e b x) ∧ IsUnit J.det ∧ G (z (e b x))=E.transpose*H*E)
    (static:∀x,x∉S true∪S false→|v x|≤B ∨
      let H:=F.metricAt s x (actualFillingNativeADMRead x (A.chart x x))
      H.det<0 ∧ H.transpose=H ∧ (H⁻¹) 0 0<0 ∧
      (∃L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        ∀a b,actualFillingPair4 H a b=graphMinkowskiPair (L a) (L b)) ∧ ∀i:Ix3,H i.succ 0=0)
    (a b J m₀ Mt ma K₀:ℝ)(ap:0<a)(bp:0<b)(Jp:0≤J)(m₀p:0<m₀)(Mtp:0≤Mt)(map:0<ma)(K₀p:0≤K₀):
    let Q:Set SpaceModel:={y|R₀<‖y‖}∩ball (0:SpaceModel) (2*R)
    let p(y:SpaceModel):=horizonWrittenDualVector (fderiv ℝ w y)
    (∀b,(e b) '' (S b)=Q)→Q⊆K→K⊆O→
    (∀y∈Q,
      let q:=(G (z y))⁻¹
      q.transpose=q ∧ m₀≤Real.sqrt (-(G (z y)).det) ∧ Real.sqrt (-(G (z y)).det)≤Mt ∧
      0< -q 0 0 ∧ -q 0 0≤a ∧ ma≤Real.sqrt (-q 0 0) ∧
      (∀ i:Ix3,|q i.succ 0|≤K₀*actualOuterGraphShiftL2Majorant y) ∧
      |-(∑ i:Ix3,q i.succ 0*p y i)|≤J*‖p y‖ ∧
      b*‖p y‖^2≤∑i:Ix3,∑j:Ix3,q i.succ j.succ*p y i*p y j)→
    let M:=max 1 ((a+2*J)/b)
    let E:=(m₀/Real.sqrt (a+2*J*M))*b
    let L:=3*Mt/ma*K₀
    ∀b₀ x,x∈(e b₀).source→e b₀ x∈Q→
      |u x|≤B+2*(8/(3*((volume : Measure SpaceModel).real (ball (0:SpaceModel) 1))))*
        (M*graphUnitAreaPrice+Real.sqrt graphUnitAreaPrice*(L*Real.sqrt (128*Real.pi)/E)):=by
  intro Q p images QK KO slots M E L
  obtain ⟨weak,smooth,positive⟩:=
    c30rTod5_the_same_true_parameter_solution_pays_its_smooth_harmonic_height_its_positive_pressure_and_the_unweighted_weak_test_in_the_original_reference_density
      A F s u v U V he P zero B Bp localize e base S Q ms sub apart images copy w G z hread
      (fun b y hy=>gS y (target b ▸ hy)) (fun b y hy=>gD y (target b ▸ hy))
      ref refC physical static
  have sm:ContDiffOn ℝ ∞ w O:=target true ▸ smooth
  have pp:∀y∈O,0<stationaryGraphPressure G (fun _ i=>fderiv ℝ w y (endUnitAxis i)) (z y):=
    fun y Y=>positive y ((target true).symm ▸ Y)
  have W:=c30rTod5_the_actual_cartesian_old_ring_uniformly_bounds_its_same_height_from_its_fast_shift_and_its_own_weak_test
    R R₀ B Rp r₀ Bp O K Oo Kc w wc sm G z gC gD pp rim a J b m₀ Mt ma K₀ Jp bp m₀p Mtp map K₀p ap QK KO slots weak
  intro b₀ x xs xQ
  have e₀:(u∘(e b₀).symm) (e b₀ x)=w (e b₀ x):=(hread b₀ x xs).eq_of_nhds
  have row:u x=w (e b₀ x):=((congrArg u ((e b₀).left_inv xs)).symm.trans e₀)
  rw [row]
  exact W (e b₀ x) xQ

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_deformed_outer_graph_and_its_original_reference_volume_pay_the_uniform_physical_cartesian_height
