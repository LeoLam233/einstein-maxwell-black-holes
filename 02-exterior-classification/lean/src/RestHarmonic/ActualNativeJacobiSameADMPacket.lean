import integration_tod3.RestActualOriginalNativeProductHarmonicMetric
import integration_tod3.RestActualNativeFoliationCanonicalLapse
import integration_tod3.RestActualOriginalGraphNativeGlobalJacobi
import integration_tod3.RestActualGraphPhysicalShiftPrices
import integration_tod3.RestActualHarmonicClosedOrbitRadii

/-! Attach the true common original Jacobi lapse to the same actual
harmonic ADM end. No independently supplied far h, N, chart match,
or closed tail remains. The only quantitative input is the first
two rates of the original graph height. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function StationaryRicci ChartCovariance Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4700000

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem rest_mass_actual_global_Jacobi_uses_the_same_ADM_outer_packet
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ)
    (u : OrbitSpace H.flow H.outside→ℝ)
    (A : ActualSpatialMetricAtlas (OrbitSpace H.flow H.outside)) (p : OrbitSpace H.flow H.outside)
    (N Q : OrbitSpace H.flow H.outside→ℝ)
    (P : RestMassActualAtlasFoliationChart A N Q p) (pt : P.τ=0)
    (R : ℝ) (RP : D.productRadius≤R) (RD : D.cutRadius≤R)
    (eT : (A.chart p).target={x|R<‖x‖})
    (cut : ∀ y∈(A.chart p).target,(D.product (0,(A.chart p).symm y)).val=
      restMassActualOriginalHarmonicTailPoint H D.a D.a0 D.m D.A.inverseChart (restTimeWrittenSlice τ y))
    (T B : ℝ) (RT : R≤T) (B0 : 0≤B) :
    letI : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    ContMDiff CutModel RModel ∞ u →
    ContMDiffOn NativeSpaceModel CutModel ∞ (A.chart p).symm (A.chart p).target →
    let S := restMassActualOriginalGraphGlobalProduct D.product u
    EqOn P.W.metric (restMassActualNativeSpacetimeTensorPull
      (fun x=>(restMassActualProductChartRead S (A.chart p) D.a⁻¹ x).val) H.g)
      (restActualGraphProjection ⁻¹' (A.chart p).target) →
    let v := restMassActualOriginalGraphHarmonicHeight H τ D (A.chart p) u
    (∀ x : SpaceModel,T<‖x‖ → ∀ i : Ix3,
      |normCutSpatialPartial v x i|≤B/‖x‖ ∧
        ∀ j : Ix3,|normCutSpatialPartial (fun y=>normCutSpatialPartial v y i) x j|≤B/‖x‖^2) →
    let C := (restMassActualSameOriginalWholeStationaryShear H τ D D.cutRadius le_rfl).toPhysicalChart
    ∃ W : RestMassOriginalPhysicalGraphFar C τ,T≤W.R ∧ W.v=v ∧
      EqOn (A.metric p) W.h (restActualExteriorOpen W.R) ∧
      EqOn (N ∘ (A.chart p).symm) W.N (restActualExteriorOpen W.R) ∧
      restActualExteriorOpen W.R⊆(A.chart p).target ∧
      (∀ r>W.R,IsClosed {q|q∈(A.chart p).source ∧ r≤‖(A.chart p) q‖}) ∧
      Tendsto (fun r=>restActualExteriorAngularFlux (restMassNativeLapseDensityCurrent W.h W.N) r)
        atTop (𝓝 (4*Real.pi*D.sameADMMass)) := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  intro uC eI
  let e := A.chart p
  let S := restMassActualOriginalGraphGlobalProduct D.product u
  let v := restMassActualOriginalGraphHarmonicHeight H τ D e u
  let C := (restMassActualSameOriginalWholeStationaryShear H τ D D.cutRadius le_rfl).toPhysicalChart
  change EqOn P.W.metric (restMassActualNativeSpacetimeTensorPull
      (fun x=>(restMassActualProductChartRead S e D.a⁻¹ x).val) H.g)
      (restActualGraphProjection ⁻¹' e.target) →
    (∀ x : SpaceModel,T<‖x‖ → ∀ i : Ix3,
      |normCutSpatialPartial v x i|≤B/‖x‖ ∧
        ∀ j : Ix3,|normCutSpatialPartial (fun y=>normCutSpatialPartial v y i) x j|≤B/‖x‖^2) →
    ∃ W : RestMassOriginalPhysicalGraphFar C τ,T≤W.R ∧ W.v=v ∧
      EqOn (A.metric p) W.h (restActualExteriorOpen W.R) ∧
      EqOn (N ∘ e.symm) W.N (restActualExteriorOpen W.R) ∧ restActualExteriorOpen W.R⊆e.target ∧
      (∀ r>W.R,IsClosed {q|q∈e.source ∧ r≤‖e q‖}) ∧
      Tendsto (fun r=>restActualExteriorAngularFlux (restMassNativeLapseDensityCurrent W.h W.N) r)
        atTop (𝓝 (4*Real.pi*D.sameADMMass))
  intro met hV
  let L := restMassActualWholeTubeCriticalData H τ D D.cutRadius le_rfl
  have tail (x : SpaceModel) (hx : D.cutRadius<‖x‖) :
      restTimeWrittenSlice τ x∈normActualRestPhysicalFarCoordinates D.cutRadius := by
    change D.cutRadius<‖normOriginalRestDensitySpatialCL (restTimeWrittenSlice τ x)‖
    rwa [rest_mass_actual_harmonic_slice_density_projection]
  have vC := rest_mass_actual_original_graph_harmonic_height_is_same_smooth_scalar H τ D e u eI uC
  obtain ⟨Rc,_,cl⟩ := rest_mass_actual_harmonic_orbit_closed_radii_from_same_original_tail H τ D R RP e eT cut
  let T₁ := max T Rc
  have TT : T≤T₁ := le_max_left _ _
  have tr (x : SpaceModel) (hx : T₁<‖x‖) : x∈e.target := by
    rw [eT]
    exact ((RT.trans TT).trans_lt hx)
  obtain ⟨K,J,K1,TK,J0,price⟩ := rest_mass_actual_graph_height_first_two_prices_supply_same_shift
    L tail v T₁ (vC.mono tr) B B0 (fun x hx=>hV x (TT.trans_lt hx))
  let U := normActualRestPhysicalFarCoordinates K
  let ψ := restActualGraphTimeShear v
  let G := restActualOriginalAdaptedMetric C v
  have Uo : IsOpen U := norm_actual_rest_physical_far_open K
  have Rk : R≤K := RT.trans (TT.trans TK)
  have TK' : T≤K := TT.trans TK
  have RkC : D.cutRadius≤K := RD.trans Rk
  have vK : ContDiffOn ℝ ∞ v (restActualExteriorOpen K) :=
    vC.mono (fun x h=>tr x (TK.trans_lt h))
  have pj : MapsTo restActualGraphProjection U (restActualExteriorOpen K) := by
    intro z hz
    change K<‖restActualGraphProjection z‖
    rw [rest_mass_actual_harmonic_true_graph_projection_eq_spatial]
    exact hz
  have into (z : SpaceTimeModel) (hz : z∈U) : ψ z∈U :=
    rest_mass_actual_harmonic_graph_shear_maps_whole_same_tube v K hz
  have Fto : MapsTo ψ U (normActualRestPhysicalFarCoordinates D.cutRadius) :=
    fun z hz=>RkC.trans_lt (into z hz)
  have Slice (t : ℝ) (x : SpaceModel) (hx : K<‖x‖) : restTimeWrittenSlice t x∈U := by
    change K<‖normOriginalRestDensitySpatialCL (restTimeWrittenSlice t x)‖
    rwa [rest_mass_actual_harmonic_slice_density_projection]
  have sliceDom : MapsTo (restTimeWrittenSlice τ) (restActualExteriorOpen K) U :=
    fun y hy=>Slice τ y hy
  have ribbon (x : SpaceModel) (hx : K<‖x‖) (t : ℝ) (_ : t∈uIcc τ (τ+v x)) :
      restTimeWrittenSlice t x∈normActualRestPhysicalFarCoordinates D.cutRadius :=
    RkC.trans_lt (Slice t x hx)
  have eDom (z : SpaceTimeModel) (hz : z∈U) : restActualGraphProjection z∈e.target :=
    tr _ (TK.trans_lt (pj hz))
  have localOriginal := rest_mass_actual_native_product_metric_reads_same_harmonic_fields
    H τ D R RD RP e cut eI
  have Agraph := (rest_mass_actual_native_graph_adapted_tensor_and_spatial_slice
    D.product u e D.a⁻¹ (inv_ne_zero D.a0.ne') uC D.productSmooth eI H.g).1
  have same (z : SpaceTimeModel) (hz : z∈U) : P.W.metric z=G z := by
    have h0 := met (eDom z hz)
    have e0 := Agraph (eDom z hz)
    let g := restMassActualNativeSpacetimeTensorPull
      (fun x=>(restMassActualProductChartRead D.product e D.a⁻¹ x).val) H.g
    have E : g (ψ z)=C.metric (ψ z) :=
      localOriginal ⟨eDom _ (into z hz),Rk.trans_lt (into z hz)⟩
    have V : (fun y=>(D.a⁻¹)⁻¹*u (e.symm y))=v := by
      funext y
      change (D.a⁻¹)⁻¹*u (e.symm y)=D.a*u (e.symm y)
      rw [inv_inv]
    change actualCoordinatePull (restActualGraphTimeShear (fun y=>(D.a⁻¹)⁻¹*u (e.symm y))) g z=_
      at e0
    rw [V] at e0
    change P.W.metric z=actualCoordinatePull ψ C.metric z
    exact h0.trans (e0.symm.trans (congrArg
      (fun X : Matrix Ix4 Ix4 ℝ=>(actualChartJacobian ψ z).transpose*X*actualChartJacobian ψ z) E))
  have oneSlice (z : SpaceTimeModel) (hz : z∈U) :
      G z=G (restTimeWrittenSlice τ (restActualGraphProjection z)) := by
    have dv : DifferentiableAt ℝ v (restActualGraphProjection z) :=
      ((vK _ (pj hz)).contDiffAt ((rest_actual_exterior_isOpen K).mem_nhds (pj hz))).differentiableAt (by simp)
    exact rest_mass_actual_adapted_whole_tube_metric_is_constant_on_spatial_fiber C v z
      (RkC.trans_lt hz) dv τ
  have SP (z : SpaceTimeModel) (hz : z∈U) : 0<(restMassPhysicalSpatialBlock G z).det := by
    let x := restActualGraphProjection z
    have xdom : x∈e.target := eDom z hz
    have vz : P.W.metric (restTimeWrittenSlice 0 x)=G z := by
      have Z := oneSlice (restTimeWrittenSlice 0 x) (Slice 0 x (pj hz))
      rw [rest_actual_graph_projection_slice] at Z
      exact (same _ (Slice 0 x (pj hz))).trans (Z.trans (oneSlice z hz).symm)
    have P0 := P.W.spatialMetric_positive_det P.τ x (P.along xdom)
    rw [pt] at P0
    change 0<(restMassPhysicalSpatialBlock P.W.metric (restTimeWrittenSlice 0 x)).det at P0
    have PE : restMassPhysicalSpatialBlock P.W.metric (restTimeWrittenSlice 0 x)=
        restMassPhysicalSpatialBlock G z := congrArg
          (fun Y : Matrix Ix4 Ix4 ℝ=>Matrix.of (fun i j : Ix3=>Y i.succ j.succ)) vz
    rwa [PE] at P0
  let W := restMassTrueOriginalGraphFarFromHeight C τ K K1 v vK U Uo pj Fto sliceDom ribbon SP J J0 price
  have metrics (x : SpaceModel) (hx : K<‖x‖) : P.W.metric (restTimeWrittenSlice 0 x)=G (restTimeWrittenSlice τ x) := by
    have E := oneSlice (restTimeWrittenSlice 0 x) (Slice 0 x hx)
    rw [rest_actual_graph_projection_slice] at E
    exact (same _ (Slice 0 x hx)).trans E
  refine ⟨W,TK',rfl,?_,?_,fun x h=>tr x (TK.trans_lt h),
    fun r rW=>cl r (((le_max_right T Rc).trans TK).trans_lt rW),?_⟩
  · intro x hx
    change K<‖x‖ at hx
    have hR := P.hReads (tr x (TK.trans_lt hx))
    rw [pt] at hR
    change A.metric p x=restMassPhysicalSpatialBlock P.W.metric (restTimeWrittenSlice 0 x) at hR
    exact hR.trans (congrArg
      (fun X : Matrix Ix4 Ix4 ℝ=>Matrix.of (fun i j : Ix3=>X i.succ j.succ)) (metrics x hx))
  · intro x hx
    change K<‖x‖ at hx
    have xD := tr x (TK.trans_lt hx)
    have hR := P.nReads xD
    rw [pt] at hR
    have xP : restTimeWrittenSlice 0 x∈P.U := by
      have Z := P.along xD
      rwa [pt] at Z
    have ns := rest_mass_actual_native_foliation_lapse_is_canonical P.W (restTimeWrittenSlice 0 x) xP
    change N (e.symm x)=restMassTrueGraphLapse G (restTimeWrittenSlice τ x)
    refine hR.trans (ns.trans ?_)
    unfold restMassTrueGraphLapse
    rw [metrics x hx]
  · exact rest_mass_one_true_graph_actual_outer_flux_is_same_ADM L tail D.sameADMMass
      (rest_mass_actual_whole_tube_has_same_ADM H τ D D.cutRadius le_rfl) W

#print axioms rest_mass_actual_global_Jacobi_uses_the_same_ADM_outer_packet
end
end EMClassification.Tod3.RestHarmonic
