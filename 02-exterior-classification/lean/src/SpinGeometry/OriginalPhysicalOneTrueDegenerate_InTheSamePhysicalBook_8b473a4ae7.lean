
import C30RSeatSpin.OriginalPhysicalTheSameFinalGaussSectionAndItsTruePositiveCylinderLimitGiveUniformWholeEndVolumeAndInverseBoundsR3
import C30RSeatSpin.OriginalPhysicalBothTrueScaledChartInversesPayTheSameInducedMetricDeterminantAndItsIntrinsicGaussScalar
import C30RSeatSpin.OriginalPhysicalTheSameFinalSectionAndItsActualScaledEndSpacetimeRowsPayBothGaussCurrentsAndTheirOwnScalarR3
import C30RSeatSpin.OriginalPhysicalTheSameTrueScaledEndInverseMetricPricesTheActualSpinGradientOfItsLogarithmicCutoffR2

/-! The actual degenerate end estimate in the measured Gauss and Spin
book uses its very own fixed-alpha graph. The unit log slab, its metric,
its corrected Komar and Maxwell contractions, and the derivative of the
same logarithm all come from the same native angular room. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology MeasureTheory Matrix
open Tod4 SpinClifford SpinEnd RestHarmonic ChartCovariance Recovery PairedGeometry StationaryRicci
open scoped Topology ContDiff Manifold Matrix BigOperators ENNReal
noncomputable section
set_option autoImplicit false

local notation "E₂" => (ℝ × ℝ)
local notation "PC" => 𝓘(ℝ,E₂)
local notation "KM" => RModel.prod PC
variable {M S C : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
  [TopologicalSpace C] [ChartedSpace E₂ C] [IsManifold PC ∞ C] [CompactSpace C]
local notation "Q" => OrbitSpace H.flow H.outside

theorem one_original_degenerate_alpha_collar_supplies_the_same_physical_volume_spin_gradient_two_currents_and_intrinsic_curvature_bounds_for_all_its_late_points
    [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q] [Nonempty Q]
    (D : RestActualOriginalPhysicalEndReceipt H τ) (σ : Q→H.actualOutsideOpen) (phase : ℝ)
    (A : ActualSpatialMetricAtlas Q) (P : RestActualNativeSection A H.outside)
    (F : ActualC30RMarkedSpinLift A) (E Z : RestActualSpatialDivergenceField A)
    (k : OpenPartialHomeomorph Q (ℝ×C)) (b : ℝ) (kt : k.target=Ioi b×ˢ(univ:Set C)) :
    letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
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
    ∃ (I : Finset C) (K : ↥I→Set E₂) (e : ℝ→↥I→OpenPartialHomeomorph Q SpaceModel),
      let W := fun i=>originalCylinderAxisCL ⁻¹' (Icc (Real.exp (-1)) 1×ˢK i)
      let s₀ := fun s i=>P.lift ∘ (e s i).symm
      let h := fun s i=>restMassActualNativeSpatialSectionPull (s₀ s i) g
      (∀ i,IsCompact (W i) ∧ IsCompact (K i)) ∧
      ∀g₀ : ↥I→SpatialCov2,
        (∀i,ContinuousOn (g₀ i) (W i)) → (∀i,∀y∈W i,0<(g₀ i y).det) →
        (∀i,TendstoUniformlyOn (fun s:ℝ=>h s i) (g₀ i) atTop (W i)) →
        ∀ (T L : ℝ),0≤L →
          (∀s≥T,∀i,∀y∈W i,
            (∀j l,|restMassActualNativeSpatialSectionPull (s₀ s i) B y j l|≤L ∧
              |restMassActualNativeSpatialSectionPull (s₀ s i) Ω y j l|≤L) ∧
            (∀j,|a (s₀ s i y) (mfderiv NativeSpaceModel STModel (s₀ s i) y (endUnitAxis j))|≤L) ∧
            |actualNativeFullScalarCurvature (h s i) y|≤L) →
          ∃ (V U J₁ J₂ R : ℝ),0≤V ∧ b<R ∧
            (∀s≥R,A.volume {q | q∈k.source ∧ d q∈Icc s (s+1)}≤ENNReal.ofReal V) ∧
            ∀q∈k.source,R≤d q→
              let w := F.nativeScalarGradient q (d ∘ (A.chart q).symm) (A.chart q q)
              SpinClifford.dot w w≤U ∧ |E.pairing d q|≤J₁ ∧ |Z.pairing d q|≤J₂ ∧
                |actualNativeFullScalarCurvature (A.metric q) (A.chart q q)|≤L := by
  letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  letI : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold
  intro g pair B Ω a d lift written sym pos eR zR cF cI kF kI
  have gram (p : Q) (y : SpaceModel) : A.metric p y=P.nativeForm g p y := by
    rw [written]
    unfold RestActualNativeSection.nativeForm
    rw [lift]
    rfl
  obtain ⟨I,K,e,compact,calendar,volume⟩ :=
    the_same_actual_alpha_collar_supplies_its_open_logarithm_measure_and_inverse_metric_on_every_late_physical_window
      A P g cF (fun p y _=>gram p y) k b kt kF kI
  let W := fun i=>originalCylinderAxisCL ⁻¹' (Icc (Real.exp (-1)) 1×ˢK i)
  let s₀ := fun s i=>P.lift ∘ (e s i).symm
  let h := fun s i=>restMassActualNativeSpatialSectionPull (s₀ s i) g
  refine ⟨I,K,e,compact,?_⟩
  intro g₀ gC gP gL T L Ln price
  obtain ⟨V,J,R,Vn,Jp,Rb,est⟩ := volume g₀ gC gP gL
  let R₀ := max T R
  let n := Real.exp (-1)
  refine ⟨V,9*J*(n⁻¹)^2,3*n⁻¹*(L/Real.sqrt ((6*J^3)⁻¹)),
    3*n⁻¹*(27*J^2*L*L),R₀,Vn,Rb.trans_le (le_max_right _ _),
    fun s hs=>(est s ((le_max_right _ _).trans hs)).1,?_⟩
  intro q hq dq
  let s := d q
  have Rs : R≤s := (le_max_right _ _).trans dq
  have Ts : T≤s := (le_max_left _ _).trans dq
  have bs : b<s := Rb.trans_le Rs
  obtain ⟨i,qe,zW⟩ := (calendar s bs).2 q hq ⟨le_rfl,by dsimp only [s,d];linarith⟩
  let c := e s i
  let y := c q
  have Ye : y∈c.target := c.map_source qe
  have pn : 0<n := Real.exp_pos _
  have az : n≤y 0 := zW.1.1
  have eS := (calendar s bs).1 i
  have vr := (est s Rs).2 i y zW
  have ep : 0<Real.exp (-s) := Real.exp_pos _
  have qlog : EqOn (d ∘ c.symm) (fun y=>-Real.log (Real.exp (-s)*y 0)) c.target :=
    fun y hy=>eS.2.2.2.2 y hy
  let p := A.chart q
  have pp := A.memSource q
  have dAt : DifferentiableAt ℝ (d ∘ p.symm) (p q) := by
    have pj : ContMDiff KM RModel ∞ (Prod.fst:ℝ×C→ℝ) := contMDiff_fst
    have dsm : ContMDiffOn CutModel RModel ∞ d k.source := pj.comp_contMDiffOn kF
    have df : ContMDiffAt CutModel RModel ∞ d (p.symm (p q)) := by
      rw [p.left_inv pp];exact dsm.contMDiffAt (k.open_source.mem_nhds hq)
    have dr := (cI q).contMDiffAt (p.open_target.mem_nhds (p.map_source pp))
    exact (contMDiffAt_iff_contDiffAt.mp (df.comp (p q) dr)).differentiableAt (by simp)
  have detEvery := (the_actual_scaled_section_det_and_scalar_come_from_its_same_original_positive_Gauss_metric_without_an_independent_scaled_positivity_price
    P g c q eS.2.1 eS.2.2.1 (cF q) (cI q) (fun y _=>gram q y) (sym q) (pos q)).1
  obtain ⟨rC,cov,_⟩ := one_actual_section_restricts_every_spacetime_bilinear_and_covector_by_the_same_true_scaled_end_columns
    P c q q qe pp eS.2.2.1 (cF q)
  have gramTrue := cov g
  rw [←gram q (p q)] at gramTrue
  have grad := the_actual_spin_gradient_of_the_same_log_depth_is_bounded_by_the_true_scaled_inverse_metric_on_each_genuine_end_chart
    F c q qe d dAt (rC.differentiableAt (by simp)) (h s i y) vr.1 J Jp.le
    (fun j l=>(vr.2 j l).2) c.target c.open_target Ye (Real.exp (-s)) n ep pn az qlog gramTrue
  have ob := price s Ts i y zW
  obtain ⟨eb,zb,_,curv⟩ :=
    the_actual_final_section_scaled_end_bounds_its_own_physical_Gauss_current_pairings_and_its_exact_full_intrinsic_scalar
      D σ phase A P E Z c q qe d c.target c.open_target Ye (Real.exp (-s)) n ep pn az qlog
      J J L L L L Jp.le Jp lift (written q) (eR q) zR (cF q) eS.2.2.1 dAt (sym q) (pos q)
      (fun y hy=>(detEvery y hy).2) (fun j l=>(vr.2 j l).1) (fun j l=>(vr.2 j l).2)
      (fun j l=>(ob.1 j l).1) (fun j l=>(ob.1 j l).2) ob.2.1 ob.2.2
  exact ⟨grad,eb,zb,curv⟩
end
end EMClassification.Tod3.C30RSeatFlux

#print axioms EMClassification.Tod3.C30RSeatFlux.one_original_degenerate_alpha_collar_supplies_the_same_physical_volume_spin_gradient_two_currents_and_intrinsic_curvature_bounds_for_all_its_late_points
