import C30RSeatSpin.OriginalPhysicalTheActualOldJacobiLapseInEveryWritableEndRoomIsTheSameTrueSpacetimeToInducedVolumeRatioR2
import C30RSeatSpin.OriginalPhysicalTheTrueScaledKillingFieldAndWrittenMetricGiveItsOwnUniformOriginalStationaryNormRemainderR3
import integration_tod3.RecoveryActualOriginalHarmonicProductChartReadsItsTrueStationaryAndSpaceJets

/-! A normal computed in an actual co-rotating room of the one old
section gives the lapse of its existing Jacobi book. The proof
compares the signs only through the common physical metric; it
does not need a uniform old-angle Gram on the narrowing end. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function Matrix Tod4 SpinClifford StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 6200000
local notation "E" => SpaceTimeModel
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace E M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

private theorem same_old_physical_lapse_bilinear_eval (G : Cov2) (z a b : E) :
    frameTwoEval (G z) a.ofLp b.ofLp=chartB G z a b := by
  rw [chartB_eval]
  simp only [frameTwoEval,dotProduct,Matrix.mulVec,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>?_))
  ring

theorem the_measured_old_Jacobi_lapse_is_the_absolute_original_Killing_pairing_of_every_true_unit_normal_on_its_one_section
    (D : RestActualOriginalPhysicalEndReceipt H τ) {u : Q→ℝ}
    {a : OpenPartialHomeomorph Q SpaceModel} (Ka : RestMassActualOneGraphNativeADMBook H τ D u a)
    (tag : Ka.hasNativeWindows) (q : Q) :
    letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
    let σ := restMassActualOriginalGraphSection H τ D u
    ContMDiff CutModel RModel ∞ u →
    ∀ ν : TangentSpace STModel (σ q),H.g (σ q) ν ν= -1 →
      (∀ w:TangentSpace CutModel q,H.g (σ q) ν (mfderiv CutModel STModel σ q w)=0) →
      |Ka.N q|=|H.g (σ q) ν (D.a⁻¹ • H.T (σ q))| := by
  letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  intro σ uc ν unit orth
  let e := Ka.atlas.chart q
  let x := e q
  let z := restTimeWrittenSlice 0 x
  let X := restMassActualOriginalGraphGlobalProduct D.product u
  let write := fun w:E=>(restMassActualProductChartRead X e D.a⁻¹ w).val
  let raw := fun w:E=>(restMassActualProductChartRead D.product e D.a⁻¹ w).val
  let v := fun y=>((D.a⁻¹)⁻¹)*u (e.symm y)
  let ψ := restActualGraphTimeShear v
  let U := restActualGraphProjection ⁻¹' e.target
  let G := restMassActualNativeSpacetimeTensorPull write H.g
  let L : E→L[ℝ]E := mfderiv NativeSpaceTimeModel STModel write z
  have qe : q∈e.source := Ka.atlas.memSource q
  have xe : x∈e.target := e.map_source qe
  have zu : z∈U := by
    change restActualGraphProjection (restTimeWrittenSlice 0 x)∈e.target
    rw [rest_actual_graph_projection_slice]
    exact xe
  have Uopen : IsOpen U := e.open_target.preimage restActualGraphProjection.continuous
  have ec := Ka.smoothCharts.1 q
  have ei := Ka.smoothCharts.2 q
  have XS := rest_mass_actual_original_graph_global_product_smooth_both_ways D.product u uc
    D.productSmooth D.productInverseSmooth
  have xf : ∀ t y,(X (t,y)).val=H.flow.eval t (X (0,y)).val :=
    rest_mass_actual_graph_global_product_has_same_flow D.product u D.flow
  obtain ⟨_,_,_,GS,_,gD,_⟩ := rest_mass_actual_any_true_product_orbit_chart_reads_original_electrovac
    X e D.a⁻¹ (inv_ne_zero D.a0.ne') XS.1 XS.2 ec ei xf
  have Gdet : (G z).det≠0 := (gD z zu).1.ne
  have wC : ContMDiffOn NativeSpaceTimeModel STModel ∞ write U :=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp_contMDiffOn
      (rest_mass_actual_product_chart_read_smooth X e D.a⁻¹ XS.1 ei)
  have rawC : ContMDiffOn NativeSpaceTimeModel STModel ∞ raw U :=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp_contMDiffOn
      (rest_mass_actual_product_chart_read_smooth D.product e D.a⁻¹ D.productSmooth ei)
  have thin : write ∘ restTimeWrittenSlice 0=σ ∘ e.symm := by
    funext y
    exact congrArg Subtype.val
      (rest_mass_actual_graph_global_product_true_thin_section D.product u e D.a⁻¹ y)
  have same : write z=σ q := by
    have A := congrFun thin x
    change write z=σ (e.symm (e q)) at A
    rwa [e.left_inv qe] at A
  have pair (a b : E) : chartB G z a b=H.g (σ q) (L a) (L b) :=
    (C30RSeatFlux.the_native_spacetime_tensor_written_with_the_actual_event_differential_reads_every_pair_of_tangent_columns
      write H.g z a b).trans (congrArg (fun p:M=>H.g p (L a) (L b)) same)
  have inverse : Function.Injective L := by
    intro a b h
    apply rest_mass_actual_written_metric_right_slot_nondegenerate G z a b (isUnit_iff_ne_zero.mpr Gdet)
    intro v
    rw [pair,pair,h]
  have onto : Function.Surjective L := LinearMap.injective_iff_surjective.mp inverse
  obtain ⟨n,nn⟩ := onto ν
  have eIC : MDifferentiableAt NativeSpaceModel CutModel e.symm x :=
    ((ei x xe).contMDiffAt (e.open_target.mem_nhds xe)).mdifferentiableAt (by simp)
  have σC : MDifferentiableAt CutModel STModel σ (e.symm x) :=
    ((rest_mass_actual_global_graph_section_is_smooth H τ D u uc).contMDiffAt
      (x:=e.symm x)).mdifferentiableAt (by simp)
  have thinD : HasMFDerivAt NativeSpaceModel NativeSpaceTimeModel (restTimeWrittenSlice 0) x
      restSpatialToSpaceTime := (rest_time_written_slice_hasFDerivAt 0 x).hasMFDerivAt
  have wd : MDifferentiableAt NativeSpaceTimeModel STModel write z :=
    ((wC z zu).contMDiffAt (Uopen.mem_nhds zu)).mdifferentiableAt (by simp)
  have space (i : Ix3) : L (eAxis i.succ)=
      mfderiv CutModel STModel σ q (mfderiv NativeSpaceModel CutModel e.symm x (endUnitAxis i)) := by
    have t := congrArg (fun w:SpaceModel→M=>
      (mfderiv NativeSpaceModel STModel w x (endUnitAxis i):E)) thin
    change (mfderiv NativeSpaceModel STModel (write ∘ restTimeWrittenSlice 0) x (endUnitAxis i):E)=
      (mfderiv NativeSpaceModel STModel (σ ∘ e.symm) x (endUnitAxis i):E) at t
    rw [mfderiv_comp x wd thinD.mdifferentiableAt,
      mfderiv_comp x σC eIC,thinD.mfderiv] at t
    change L (restSpatialToSpaceTime (endUnitAxis i))=
      (mfderiv CutModel STModel σ (e.symm x)
        (mfderiv NativeSpaceModel CutModel e.symm x (endUnitAxis i)):E) at t
    have U : L (restSpatialToSpaceTime (endUnitAxis i))=L (eAxis i.succ) :=
      congrArg (fun a:E=>L a) (rest_spatial_to_true_axes i)
    exact U.symm.trans (t.trans (congrArg (fun y:Q=>(mfderiv CutModel STModel σ y
      (mfderiv NativeSpaceModel CutModel e.symm x (endUnitAxis i)):E)) (e.left_inv qe)))
  have nU : chartB G z n n= -1 := by rw [pair,nn]; exact unit
  have nS (i : Ix3) : chartB G z n (eAxis i.succ)=0 := by
    rw [pair,nn,space]
    exact orth _
  have vC : ContDiffOn ℝ ∞ v e.target := by
    have d : ContMDiffOn NativeSpaceModel RModel ∞ (u ∘ e.symm) e.target :=
      (uc.contMDiffOn (s:=Set.univ)).comp ei (fun _ _=>Set.mem_univ _)
    exact contDiffOn_const.mul (contMDiffOn_iff_contDiffOn.mp d)
  have ψU : ψ z∈U := by
    change restActualGraphProjection (restActualGraphTimeShear v z)∈e.target
    rw [rest_mass_actual_graph_time_shear_keeps_true_spatial_projection]
    exact zu
  have Tder : fderiv ℝ ψ z (eAxis 0)=eAxis 0 := by
    have vp : DifferentiableAt ℝ v (restActualGraphProjection z) :=
      ((vC _ zu).contDiffAt (e.open_target.mem_nhds zu)).differentiableAt (by simp)
    have d := ((hasFDerivAt_id (𝕜:=ℝ) z).add
      ((vp.hasFDerivAt.comp z restActualGraphProjection.hasFDerivAt).smul_const (eAxis 0))).fderiv
    change fderiv ℝ ψ z=_ at d
    rw [d]
    simp [rest_actual_graph_projection_axis0]
  have rD : MDifferentiableAt NativeSpaceTimeModel STModel raw (ψ z) :=
    ((rawC (ψ z) ψU).contMDiffAt (Uopen.mem_nhds ψU)).mdifferentiableAt (by simp)
  have ψD : MDifferentiableAt NativeSpaceTimeModel NativeSpaceTimeModel ψ z :=
    (contMDiffAt_iff_contDiffAt.mpr
      (((rest_actual_graph_time_shear_smooth v e.target vC) z zu).contDiffAt (Uopen.mem_nhds zu))).mdifferentiableAt
        (by simp)
  have compose : write=raw ∘ ψ := by
    funext w
    exact congrArg Subtype.val (rest_mass_actual_graph_global_product_reads_true_local_time_shear
      D.product u e D.a⁻¹ (inv_ne_zero D.a0.ne') w)
  have Tleg : L (eAxis 0)=D.a⁻¹ • H.T (σ q) := by
    have form := Recovery.actual_recovery_native_product_time_axis_is_the_normalized_original_Killing_vector
      H D e (ψ z) ψU ei
    have S : raw (ψ z)=σ q := (congrFun compose z).symm.trans same
    change (mfderiv NativeSpaceTimeModel STModel write z (eAxis 0):E)=_
    rw [compose,mfderiv_comp z rD ψD]
    change (mfderiv NativeSpaceTimeModel STModel raw (ψ z)
      (mfderiv NativeSpaceTimeModel NativeSpaceTimeModel ψ z (eAxis 0)):E)=_
    have U : (mfderiv NativeSpaceTimeModel NativeSpaceTimeModel ψ z (eAxis 0):E)=eAxis 0 := by
      rwa [mfderiv_eq_fderiv]
    have out := congrArg (fun a:E=>(mfderiv NativeSpaceTimeModel STModel raw (ψ z) a:E)) U
    exact out.trans (Eq.trans form (congrArg (fun p:M=>(D.a⁻¹ • H.T p:E)) S))
  obtain ⟨_,_,_,original⟩ :=
    the_same_measured_old_Jacobi_lapse_has_its_exact_volume_ratio_in_every_actual_smooth_end_chart_of_that_graph
      D Ka tag e q qe uc ei Gdet
  have vol :=
    the_same_unit_graph_normal_and_its_true_stationary_vector_read_the_exact_spacetime_to_induced_Gram_determinant_balance
      (G z) n.ofLp (eAxis 0).ofLp (GS z) (isUnit_iff_ne_zero.mpr Gdet)
      ((same_old_physical_lapse_bilinear_eval G z n n).trans nU)
      (fun i=>(same_old_physical_lapse_bilinear_eval G z n (eAxis i.succ)).trans (nS i))
  rw [same_old_physical_lapse_bilinear_eval G z n (eAxis 0)] at vol
  let h := restMassPhysicalSpatialBlock G z
  have ex : h.det*(Ka.N q)^2= -(G z).det := original
  have tf : h.det*(chartB G z n (eAxis 0))^2= -(G z).det := by
    change h.det*(chartB G z n (eAxis 0))^2= -(G z).det*(1:ℝ)^2 at vol
    simpa only [one_pow,mul_one] using vol
  have hn : h.det≠0 := by
    intro e
    rw [e,zero_mul] at ex
    exact Gdet (neg_eq_zero.mp ex.symm)
  have sq : (Ka.N q)^2=(chartB G z n (eAxis 0))^2 := mul_left_cancel₀ hn (ex.trans tf.symm)
  have absN : |Ka.N q|=|chartB G z n (eAxis 0)| := by
    apply le_antisymm
    · exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by simpa only [sq_abs] using sq.le)
    · exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by simpa only [sq_abs] using sq.ge)
  rw [absN,pair,nn,Tleg]

#print axioms the_measured_old_Jacobi_lapse_is_the_absolute_original_Killing_pairing_of_every_true_unit_normal_on_its_one_section
end
end EMClassification.Tod3.RestHarmonic
