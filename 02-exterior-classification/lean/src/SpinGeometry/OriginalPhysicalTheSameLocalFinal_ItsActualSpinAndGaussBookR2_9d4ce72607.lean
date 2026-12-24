import C30RSeatSpin.OriginalPhysicalOnePrescribedBufferedAngularCoverCarriesTheSameCompleteMeasuredDegenerateDiracBook

/-! The original measured/spin end is not a separately chosen family:
one actual compact physical alpha cover fixes the local charts. The
late estimates on those literal charts give one common depth and one
joint constant for every late slab and every point of the same end. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Tod4 RestHarmonic SpinClifford Recovery KNConverse ChartCovariance StationaryRicci
open scoped Topology Manifold ContDiff ENNReal BigOperators
noncomputable section
set_option autoImplicit false

local notation "Y" => (ℝ×ℝ)
local notation "W" => SpaceModel
local notation "PC" => 𝓘(ℝ,Y)
local notation "KM" => RModel.prod PC

variable {M S C : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace W S] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
  [TopologicalSpace C] [ChartedSpace Y C] [IsManifold PC ∞ C] [CompactSpace C]
local notation "Q" => OrbitSpace H.flow H.outside

set_option maxHeartbeats 2200000 in
theorem the_same_prescribed_local_final_section_estimates_collect_into_one_true_whole_end_volume_gradient_and_both_original_Gauss_current_prices
    [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q] [Nonempty Q]
    (D : RestActualOriginalPhysicalEndReceipt H τ) (σ : Q→H.actualOutsideOpen) (phase : ℝ)
    (A : ActualSpatialMetricAtlas Q) (P : RestActualNativeSection A H.outside)
    (F : ActualC30RMarkedSpinLift A) (E Z : RestActualSpatialDivergenceField A)
    (k : OpenPartialHomeomorph Q (ℝ×C)) (b : ℝ) (kt : k.target=Ioi b×ˢ(univ:Set C))
    (U : C→Set Y) (Uo : ∀i,IsOpen (U i)) (center : ∀i,chartAt Y i i∈U i) :
    letI : ChartedSpace W Q := H.actualOrbitChartedSpace
    let g := knActualPhysicalTransformedOriginalMetricOnTheWholeDOC H D σ
    let pair := knActualGlobalOriginalHorizontalCurvatureAndPairedElectricAt H D σ phase
    let B : MetricField M := fun x=>(pair x).2
    let Ω : MetricField M := fun x=>(pair x).1
    let a : (x:M)→TVec x→L[ℝ]ℝ := fun x=>g x (D.a⁻¹ • H.T x)
    let d := fun q=>(k q).1
    P.lift=(fun q=>(σ q).val) →
    (∀p y,A.metric p y=knActualOriginalSectionIntrinsicMetric A (fun q=>(σ q).val) g p y) →
    (∀p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y) →
    (∀p y,y∈(A.chart p).target→∀w:Tangent,w≠0→0<spinPhysicalQuadratic (A.metric p y) w) →
    (∀p y i,E.vector p y i=
      restMassActualNativeSectionPointSign H D.orientation (P.lift ∘ (A.chart p).symm) y*
      restActualSpatialCyclicDensity (P.nativeForm B p y) i/actualHorizontalChartDensity (A.metric p) y) →
    Z.vector=knActualPhysicalRaisedSectionCurvatureOnShift P Ω a →
    (∀p,ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart p) (A.chart p).source) →
    (∀p,ContMDiffOn NativeSpaceModel CutModel ∞ (A.chart p).symm (A.chart p).target) →
    ContMDiffOn CutModel KM ∞ k k.source → ContMDiffOn KM CutModel ∞ k.symm k.target →
    (∀(i:C) (K Kplus : Set Y) (e : ℝ→OpenPartialHomeomorph Q W),
      let W₀ := originalCylinderAxisCL ⁻¹' (Icc (Real.exp (-1)) 1×ˢK)
      let s₀ := fun s=>P.lift ∘ (e s).symm
      let h := fun s=>restMassActualNativeSpatialSectionPull (s₀ s) g
      IsCompact K → IsCompact Kplus → K⊆interior Kplus →
      Kplus⊆(chartAt Y i).target∩U i →
      (∀s>b,(e s).source={q | q∈k.source ∧ (k q).2∈(chartAt Y i).source} ∧
        ContMDiffOn CutModel CutModel ∞ (e s) (e s).source ∧
        ContMDiffOn CutModel CutModel ∞ (e s).symm (e s).target ∧ W₀⊆(e s).target ∧
        (∀y∈(e s).target,(k ((e s).symm y)).1= -Real.log (Real.exp (-s)*y 0)) ∧
        (∀y∈(e s).target,k ((e s).symm y)=(s-Real.log (y 0),(chartAt Y i).symm (originalCylinderAxisCL y).2))) →
      (∃h₀ : SpatialCov2,ContinuousOn h₀ W₀ ∧ (∀y∈W₀,0<(h₀ y).det) ∧ TendstoUniformlyOn h h₀ atTop W₀) ∧
      ∃ L≥0,∀ᶠ s : ℝ in atTop,∀y∈W₀,
        (∀j k,|restMassActualNativeSpatialSectionPull (s₀ s) B y j k|≤L ∧
          |restMassActualNativeSpatialSectionPull (s₀ s) Ω y j k|≤L) ∧
        (∀j,|a (s₀ s y) (mfderiv NativeSpaceModel STModel (s₀ s) y (endUnitAxis j))|≤L) ∧
        |actualNativeFullScalarCurvature (h s) y|≤L) →
    ∃ (V G Emax Zmax Smax R : ℝ),0≤V ∧ b<R ∧
      (∀s≥R,A.volume {q | q∈k.source ∧ d q∈Icc s (s+1)}≤ENNReal.ofReal V) ∧
      ∀q∈k.source,R≤d q→
        let w := F.nativeScalarGradient q (d ∘ (A.chart q).symm) (A.chart q q)
        SpinClifford.dot w w≤G ∧ |E.pairing d q|≤Emax ∧ |Z.pairing d q|≤Zmax ∧
          |actualNativeFullScalarCurvature (A.metric q) (A.chart q q)|≤Smax := by
  letI : ChartedSpace W Q := H.actualOrbitChartedSpace
  intro g pair B Ω a d lift written sym pos eR zR cF cI kF kI localPrices
  obtain ⟨I,K,Kplus,e,c,buff,cal,est⟩ :=
    the_same_prescribed_physical_room_family_and_its_actual_degenerate_alpha_collar_supply_all_five_native_Dirac_prices
      D σ phase A P F E Z k b kt U Uo center lift written sym pos eR zR cF cI kF kI
  have v (i : ↥I) := localPrices i.val (K i) (Kplus i) (fun n=>e n i) (c i).2 (buff i).1 (buff i).2.1 (buff i).2.2
    (fun n hn=>cal n hn i)
  choose h₀ hc hp hl using (fun i=>(v i).1)
  choose L Ln late using (fun i=>(v i).2)
  let bound := ∑i : ↥I,L i
  have bn : 0≤bound := Finset.sum_nonneg (fun i _=>Ln i)
  have bi (i : ↥I) : L i≤bound := Finset.single_le_sum (fun i _=>Ln i) (Finset.mem_univ i)
  have soon := Filter.eventually_all.mpr late
  obtain ⟨T,Tp⟩ := Filter.eventually_atTop.mp soon
  obtain ⟨V,zGrad,J₁,J₂,R,Vn,Rb,vol,point⟩ := est h₀ hc hp hl T bound bn (by
    intro s hs i y hy
    obtain ⟨f,z,r⟩ := Tp s hs i y hy
    exact ⟨fun j k=>⟨(f j k).1.trans (bi i),(f j k).2.trans (bi i)⟩,fun j=>(z j).trans (bi i),r.trans (bi i)⟩)
  exact ⟨V,zGrad,J₁,J₂,bound,R,Vn,Rb,vol,point⟩

#print axioms the_same_prescribed_local_final_section_estimates_collect_into_one_true_whole_end_volume_gradient_and_both_original_Gauss_current_prices

end
end EMClassification.Tod3.C30RSeatFlux
