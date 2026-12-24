import C30RSeatSpin.OriginalPhysicalTheSameStationaryMaximalFluxIsExactlyTheDivergenceOfItsOwnWrittenUnitNormal
import integration_tod3.RestActualOriginalGraphNativeGlobalJacobi
import integration_tod3.RestActualNativeSameProductRechart

/-! An actual stationary solution only has to pay its pointwise
maximal equation in a true open room at each original event. Its
old Jacobi book can then use any smooth physical end chart without
requiring a second PDE, a new lapse, or an orientation choice. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford ChartCovariance StationaryRicci Matrix
open scoped Topology ContDiff BigOperators Matrix Manifold
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel Y]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)}

def sameOldPhysicalPointwiseMaximalFlux
    (W : ℝ×Y≃H.actualOutsideOpen) (u : Y→ℝ)
    (e : OpenPartialHomeomorph Y SpaceModel) (c : ℝ) (x : SpaceModel) : ℝ :=
  let g := restMassActualNativeSpacetimeTensorPull
    (fun z=>(restMassActualProductChartRead W e c z).val) H.g
  let v := fun y=>c⁻¹*u (e.symm y)
  ∑ i : Ix3,normCutSpatialPartial (fun y=>stationaryGraphSpatialFlux g
    (restMassActualOriginalWrittenSlope v) (restActualGraphTimeShear v (restTimeWrittenSlice 0 y)) i) x i

theorem the_same_old_pointwise_flux_is_the_zero_of_its_own_original_adapted_normal_divergence
    (W : ℝ×Y≃H.actualOutsideOpen) (u : Y→ℝ) (e : OpenPartialHomeomorph Y SpaceModel)
    (c : ℝ) (c0 : c≠0)
    (uC : ContMDiff CutModel RModel ∞ u)
    (WC : ContMDiff (RModel.prod CutModel) STModel ∞ W)
    (WI : ContMDiff STModel (RModel.prod CutModel) ∞ W.symm)
    (eC : ContMDiffOn CutModel NativeSpaceModel ∞ e e.source)
    (eI : ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target)
    (flow : ∀ t q,(W (t,q)).val=H.flow.eval t (W (0,q)).val)
    (sp : let σ := fun q=>(W (u q,q)).val
      ∀ q (a : TangentSpace CutModel q),a≠0→
        0<H.g (σ q) (mfderiv CutModel STModel σ q a) (mfderiv CutModel STModel σ q a)) :
    let E := restMassActualOriginalGraphGlobalProduct W u
    let U := restActualGraphProjection ⁻¹' e.target
    let G := restMassActualNativeSpacetimeTensorPull
      (fun z=>(restMassActualProductChartRead E e c z).val) H.g
    IsOpen U ∧ (∀ i j,ContDiffOn ℝ ∞ (fun z=>G z i j) U) ∧
      (∀ z,(G z).transpose=G z) ∧ (∀ z∈U,(G z).det<0) ∧
      (∀ z∈U,0<(restMassPhysicalSpatialBlock G z).det) ∧
      ∀ x∈e.target,sameOldPhysicalPointwiseMaximalFlux W u e c x=0 ↔
        chartVectorDivergence G (restMassTrueGraphNormal G) (restTimeWrittenSlice 0 x)=0 := by
  let E := restMassActualOriginalGraphGlobalProduct W u
  let T := restTimeWrittenSlice 0
  let P := restActualGraphProjection
  let U := P ⁻¹' e.target
  let v := fun y=>c⁻¹*u (e.symm y)
  let ψ := restActualGraphTimeShear v
  let σ := fun q=>(W (u q,q)).val
  let g := restMassActualNativeSpacetimeTensorPull
    (fun z=>(restMassActualProductChartRead W e c z).val) H.g
  let G := restMassActualNativeSpacetimeTensorPull
    (fun z=>(restMassActualProductChartRead E e c z).val) H.g
  change IsOpen U ∧ _ ∧ (∀ z,(G z).transpose=G z) ∧ _ ∧ _ ∧ _
  have Es := rest_mass_actual_original_graph_global_product_smooth_both_ways W u uC WC WI
  have EF : ∀ t q,(E (t,q)).val=H.flow.eval t (E (0,q)).val :=
    rest_mass_actual_graph_global_product_has_same_flow W u flow
  obtain ⟨Uo,GC,_,GS,_,adaptedNeg,Gt⟩ :=
    rest_mass_actual_any_true_product_orbit_chart_reads_original_electrovac E e c c0 Es.1 Es.2 eC eI EF
  obtain ⟨_,_,_,gS,_,gL,_⟩ :=
    rest_mass_actual_any_true_product_orbit_chart_reads_original_electrovac W e c c0 WC WI eC eI flow
  have gn (z : SpaceTimeModel) (hz : z∈U) : (G z).det<0 := (adaptedNeg z hz).1
  have sliceU (x : SpaceModel) (hx : x∈e.target) : T x∈U := by
    change P (restTimeWrittenSlice 0 x)∈e.target
    rw [rest_actual_graph_projection_slice]
    exact hx
  have WS := rest_mass_actual_native_graph_adapted_tensor_and_spatial_slice W u e c c0 uC WC eI H.g
  have whole : EqOn (actualCoordinatePull ψ g) G U := WS.1
  have sl (x : SpaceModel) (hx : x∈e.target) :
      restMassPhysicalSpatialBlock G (T x)=restMassActualNativeSpatialSectionPull (σ ∘ e.symm) H.g x := by
    have same := congrArg (fun A : Matrix Ix4 Ix4 ℝ=>Matrix.of (fun i j : Ix3=>A i.succ j.succ))
      (whole (sliceU x hx))
    exact same.symm.trans (WS.2 x hx)
  have sC : ContMDiff CutModel STModel ∞ σ :=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp (WC.comp (uC.prodMk contMDiff_id))
  have gp (z : SpaceTimeModel) (hz : z∈U) : 0<(restMassPhysicalSpatialBlock G z).det := by
    let x := P z
    have xb : x∈e.target := hz
    have tr : T x+z 0 • eAxis 0=z := by
      unfold T x P
      rw [rest_mass_actual_written_time_translate_axis_exact,zero_add,
        rest_mass_actual_harmonic_true_graph_projection_eq_spatial,
        rest_mass_actual_written_time_and_space_reconstitute_same_point]
    have Eq : G z=G (T x) := by
      have h := (Gt (T x) (sliceU x xb) (z 0)).1
      rwa [tr] at h
    let A := restMassPhysicalSpatialBlock G z
    have hA : A=restMassActualNativeSpatialSectionPull (σ ∘ e.symm) H.g x :=
      (congrArg (fun B : Matrix Ix4 Ix4 ℝ=>Matrix.of (fun i j : Ix3=>B i.succ j.succ)) Eq).trans (sl x xb)
    have Hsym (i j : Ix3) : A i j=A j i :=
      congrArg (fun B : Matrix Ix4 Ix4 ℝ=>B j.succ i.succ) (GS z)
    have HP (w : Ix3→ℝ) (hw : w≠0) : 0<spinPhysicalQuadratic A w := by
      rw [hA]
      exact rest_mass_actual_native_chart_true_gram_positive_of_spacelike σ H.g e x xb eC eI sC sp w hw
    obtain ⟨hA₁,hA₂⟩ := actual_spin_coframe_gram_positive A Hsym HP
    change 0<A.det
    rw [←hA₁,Matrix.det_mul,Matrix.det_transpose]
    exact mul_pos hA₂ hA₂
  have vC : ContDiffOn ℝ ∞ v e.target := by
    have d : ContMDiffOn NativeSpaceModel RModel ∞ (u ∘ e.symm) e.target :=
      (uC.contMDiffOn (s:=Set.univ)).comp eI (fun _ _=>Set.mem_univ _)
    exact contDiffOn_const.mul (contMDiffOn_iff_contDiffOn.mp d)
  refine ⟨Uo,GC,GS,gn,gp,?_⟩
  intro x hx
  have comp (i : Ix3) : (fun y=>stationaryGraphSpatialFlux G 0 (T y) i) =ᶠ[𝓝 x]
      (fun y=>stationaryGraphSpatialFlux g (restMassActualOriginalWrittenSlope v) (ψ (T y)) i) := by
    filter_upwards [e.open_target.eventually_mem hx] with y hy
    have yU := sliceU y hy
    have ψU : ψ (T y)∈U := by
      change P (restActualGraphTimeShear v (T y))∈e.target
      rw [rest_mass_actual_graph_time_shear_keeps_true_spatial_projection]
      exact yU
    have vD : DifferentiableAt ℝ v (P (T y)) := by
      have hd := ((vC y hy).contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
      change DifferentiableAt ℝ v (restActualGraphProjection (restTimeWrittenSlice 0 y))
      rw [rest_actual_graph_projection_slice]
      exact hd
    have same := (rest_mass_actual_graph_shear_reads_original_maximal_flux g v (T y) vD
      (isUnit_iff_ne_zero.mpr (gL _ ψU).1.ne) (gS (ψ (T y)))).2 i
    have A : stationaryGraphSpatialFlux G 0 (T y) i=
        stationaryGraphSpatialFlux (actualCoordinatePull ψ g) 0 (T y) i := by
      unfold stationaryGraphSpatialFlux stationaryGraphNormalCoord stationaryGraphPressure chartVolumeDensity
      rw [whole yU]
    exact A.trans same
  have eqSum : (∑ i : Ix3,normCutSpatialPartial (fun y=>stationaryGraphSpatialFlux G 0 (T y) i) x i)=
      sameOldPhysicalPointwiseMaximalFlux W u e c x :=
    Finset.sum_congr rfl (fun i _=>congrArg (fun a : SpaceModel→L[ℝ]ℝ=>a (endUnitAxis i)) (comp i).fderiv_eq)
  have L := the_same_stationary_zero_slope_flux_equals_its_native_normal_divergence_times_physical_volume
    G U Uo GC GS gn gp (fun z hz t=>(Gt z hz t).1) x (sliceU x hx)
  change chartVectorDivergence G (restMassTrueGraphNormal G) (T x)=_ at L
  rw [eqSum] at L
  have ρ : 0<chartVolumeDensity G (T x) :=
    Real.sqrt_pos.mpr (abs_pos.mpr (gn _ (sliceU x hx)).ne)
  constructor
  · intro h
    rw [L,h,zero_div]
  · intro h
    have e := (eq_div_iff ρ.ne').mp (h.symm.trans L)
    simpa only [zero_mul] using e.symm

theorem the_same_original_old_section_solving_its_actual_flux_in_one_room_at_each_point_solves_it_in_every_genuine_end_chart
    (W : ℝ×Y≃H.actualOutsideOpen) (u : Y→ℝ) (c : ℝ) (c0 : c≠0)
    (uC : ContMDiff CutModel RModel ∞ u)
    (WC : ContMDiff (RModel.prod CutModel) STModel ∞ W)
    (WI : ContMDiff STModel (RModel.prod CutModel) ∞ W.symm)
    (flow : ∀ t q,(W (t,q)).val=H.flow.eval t (W (0,q)).val)
    (sp : let σ := fun q=>(W (u q,q)).val
      ∀ q (a : TangentSpace CutModel q),a≠0→
        0<H.g (σ q) (mfderiv CutModel STModel σ q a) (mfderiv CutModel STModel σ q a))
    (readLocal : ∀ q : Y,∃ a : OpenPartialHomeomorph Y SpaceModel,q∈a.source ∧
      ContMDiffOn CutModel NativeSpaceModel ∞ a a.source ∧
      ContMDiffOn NativeSpaceModel CutModel ∞ a.symm a.target ∧
      sameOldPhysicalPointwiseMaximalFlux W u a c (a q)=0)
    (b : OpenPartialHomeomorph Y SpaceModel)
    (bC : ContMDiffOn CutModel NativeSpaceModel ∞ b b.source)
    (bI : ContMDiffOn NativeSpaceModel CutModel ∞ b.symm b.target) :
    restMassActualOriginalProductGraphMaximalOnChart W u b c := by
  intro x hx
  change sameOldPhysicalPointwiseMaximalFlux W u b c x=0
  let q := b.symm x
  have qb : q∈b.source := b.map_target hx
  obtain ⟨a,qa,aC,aI,ax⟩ := readLocal q
  let E := restMassActualOriginalGraphGlobalProduct W u
  let T := restTimeWrittenSlice 0
  let P := restActualGraphProjection
  let U₀ := P ⁻¹' a.target
  let V := P ⁻¹' b.target
  let U := restMassActualNativeProductRechartDomain a b
  let f := restMassActualNativeProductRechart a b
  let G := restMassActualNativeSpacetimeTensorPull
    (fun z=>(restMassActualProductChartRead E a c z).val) H.g
  let F := restMassActualNativeSpacetimeTensorPull
    (fun z=>(restMassActualProductChartRead E b c z).val) H.g
  obtain ⟨_,GC,GS,adaptedNeg,GP,GR⟩ :=
    the_same_old_pointwise_flux_is_the_zero_of_its_own_original_adapted_normal_divergence
      W u a c c0 uC WC WI aC aI flow sp
  obtain ⟨Vo,FC,FS,FL,FP,FR⟩ :=
    the_same_old_pointwise_flux_is_the_zero_of_its_own_original_adapted_normal_divergence
      W u b c c0 uC WC WI bC bI flow sp
  have E_C := (rest_mass_actual_original_graph_global_product_smooth_both_ways W u uC WC WI).1
  obtain ⟨Uo,toA,toB,fC,clk,_,pull⟩ :=
    rest_mass_actual_true_product_rechart_clock_and_tensor E a b c E_C aI bC bI
  have xa : a q∈a.target := a.map_source qa
  have zU : T (a q)∈U := by
    change P (restTimeWrittenSlice 0 (a q))∈a.target∩a.symm ⁻¹' b.source
    rw [rest_actual_graph_projection_slice]
    refine ⟨xa,?_⟩
    change a.symm (a q)∈b.source
    rwa [a.left_inv qa]
  have fz : f (T (a q))=T x := by
    unfold f restMassActualNativeProductRechart T
    rw [(rest_time_written_slice_reads 0 (a q) (0:Ix3)).1,
      rest_actual_graph_projection_slice,a.left_inv qa]
    exact congrArg (restTimeWrittenSlice 0) (b.right_inv hx)
  have same := the_same_time_preserving_true_metric_rechart_keeps_the_geometric_normal_divergence
    G F f U V Uo Vo fC toB clk (fun i j=>(GC i j).mono toA) FC GS FS
    (fun z h=>adaptedNeg z (toA h)) FL (fun z h=>GP z (toA h)) FP (pull H.g) (T (a q)) zU
  have Za := (GR (a q) xa).mp ax
  apply (FR x hx).mpr
  rw [fz] at same
  exact same.trans Za

#print axioms the_same_old_pointwise_flux_is_the_zero_of_its_own_original_adapted_normal_divergence
#print axioms the_same_original_old_section_solving_its_actual_flux_in_one_room_at_each_point_solves_it_in_every_genuine_end_chart
end
end EMClassification.Tod3.RestHarmonic
