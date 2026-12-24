import integration_tod3.SpinActualNativeCayleySmooth
import _native_ldh_flux_15.C30RSeatFluxGaussLocal
import integration_tod3.RestActualNativeSameProductRechart

/-!
Actual overlap of the original stationary product. Both written
rooms are restrictions of one clock product and of the literal
original global physical tensors. In particular, the nonlinear
spatial transition is not an independent comparison function.
-/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function Matrix Tod4 SpinClifford RestHarmonic PairedGeometry
  ChartCovariance StationaryRicci Recovery
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
local notation "E" => SpaceTimeModel
local notation "GMat" => Matrix Ix3 Ix3 ℝ

theorem actual_Gauss_the_real_native_same_product_transition_preserves_the_entire_time_column
    {Y : Type*} [TopologicalSpace Y] (a b : OpenPartialHomeomorph Y SpaceModel)
    (x : E) (d : DifferentiableAt ℝ (restMassActualNativeProductRechart a b) x) :
    fderiv ℝ (restMassActualNativeProductRechart a b) x (eAxis 0)=eAxis 0 := by
  let f:=restMassActualNativeProductRechart a b
  have h (s : ℝ) : f (x+s • eAxis 0)=f x+s • eAxis 0 := by
    have sp : restActualGraphProjection (x+s • eAxis 0)=restActualGraphProjection x := by
      simp only [map_add,map_smul,rest_actual_graph_projection_axis0,smul_zero,add_zero]
    have clk : (x+s • eAxis 0) 0=x 0+s := by
      change x 0+s*(eAxis 0) 0=x 0+s
      rw [show (eAxis 0) 0=(1:ℝ) from rfl,mul_one]
    unfold f restMassActualNativeProductRechart restTimeWrittenSlice
    rw [sp,clk,add_smul]
    abel
  have hi : HasDerivAt (fun s : ℝ=>x+s • eAxis 0) (eAxis 0) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (eAxis 0)).const_add x
  have here : x+(0:ℝ) • eAxis 0=x := by simp
  have left := d.hasFDerivAt.comp_hasDerivAt_of_eq 0 hi here.symm
  have right : HasDerivAt (fun s : ℝ=>f x+s • eAxis 0) (eAxis 0) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (eAxis 0)).const_add (f x)
  have germ:(fun s:ℝ=>f (x+s • eAxis 0))=ᶠ[𝓝 0] (fun s=>f x+s • eAxis 0):=Eventually.of_forall h
  exact left.deriv.symm.trans (germ.deriv_eq.trans right.deriv)

variable {M S Y : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace E M] [ChartedSpace SpaceModel S] [ChartedSpace SpaceModel Y]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The exact source record used by this gluing theorem. Metric
and Maxwell coefficient functions are receipts for the four
literal physical tensors; only their actual open common room is
part of the record. The atlas and the Dirac slot are fixed. -/
structure ActualGaussOnePhysicalProductRoom
    (A : ActualSpatialMetricAtlas Y) (q : Y) (s : E→M)
    (g₀ F₀ B₀ Ω₀ : MetricField M) (m : Y→ℝ) (S₀ : ActualPairSlot) where
  roomDomain : Set E
  openRoom : IsOpen roomDomain
  mark : restTimeWrittenSlice 0 (A.chart q q)∈roomDomain
  within : roomDomain⊆restActualGraphProjection ⁻¹' (A.chart q).target
  g : Cov2
  F : Cov2
  B : Cov2
  C : E→GMat
  μ : E→ℝ
  metric : EqOn (restMassActualNativeSpacetimeTensorPull s g₀) g roomDomain
  electric : EqOn (restMassActualNativeSpacetimeTensorPull s F₀) F roomDomain
  magnetic : EqOn (restMassActualNativeSpacetimeTensorPull s B₀) B roomDomain
  curvature : EqOn (restMassPhysicalSpatialBlock (restMassActualNativeSpacetimeTensorPull s Ω₀)) C roomDomain
  mass : ∀ y,restTimeWrittenSlice 0 y∈roomDomain→μ (restTimeWrittenSlice 0 y)=m ((A.chart q).symm y)
  roomGram : ∀y : SpaceModel,restTimeWrittenSlice 0 y∈roomDomain→
    A.metric q y=restMassPhysicalSpatialBlock g (restTimeWrittenSlice 0 y)
  gSmooth : ∀i j,ContDiffOn ℝ ∞ (fun z=>g z i j) roomDomain
  FSmooth : ∀i j,ContDiffOn ℝ ∞ (fun z=>F z i j) roomDomain
  BSmooth : ∀i j,ContDiffOn ℝ ∞ (fun z=>B z i j) roomDomain
  CSmooth : ∀i j,ContDiffOn ℝ ∞ (fun z=>C z i j) roomDomain
  μSmooth : ContDiffOn ℝ ∞ μ roomDomain
  lorentz : ∀z∈roomDomain,(g z).det<0
  connection : ∀z∈roomDomain,MetricConnectionAt g z
  skew : ∀z∈roomDomain,(C z).transpose= -(C z)
  atMark : let z:=restTimeWrittenSlice 0 (A.chart q q)
    ∃ L : GMat,
      L.transpose*restMassPhysicalSpatialBlock g z*L=1 ∧
      S₀.K₂=matrixSq (L.transpose*actualGaussCorrectedNativeTimeShape g C z*L) ∧
      S₀.E₁=L.transpose.mulVec (actualGaussCovariantNormalOneForm (F z) (restMassTrueGraphNormal g z).ofLp) ∧
      S₀.B₁=L.transpose.mulVec (actualGaussCovariantNormalOneForm (B z) (restMassTrueGraphNormal g z).ofLp) ∧
      S₀.c=horizontalCurvatureDensityRead 1 (L.transpose*C z*L)

omit [IsManifold STModel ∞ M] in
theorem actual_Gauss_a_fixed_true_room_pays_the_same_original_mass_at_its_marked_point
    (A : ActualSpatialMetricAtlas Y) (q : Y) (s : E→M) (g F B Ω : MetricField M)
    (m : Y→ℝ) (S₀ : ActualPairSlot) (R : ActualGaussOnePhysicalProductRoom A q s g F B Ω m S₀) :
    ContinuousAt (m ∘ (A.chart q).symm) (A.chart q q) := by
  let τ:=restTimeWrittenSlice 0
  have tc : ContDiff ℝ ∞ τ:=contDiff_const.add restSpatialToSpaceTime.contDiff
  have mark := R.openRoom.mem_nhds R.mark
  have sm := (R.μSmooth.contDiffAt mark).continuousAt.comp tc.continuous.continuousAt
  apply sm.congr
  filter_upwards [tc.continuous.continuousAt (x:=A.chart q q) (R.openRoom.eventually_mem R.mark)] with y hy
  exact R.mass y hy

theorem actual_Gauss_the_same_genuine_stationary_product_and_its_original_rooms_force_one_continuous_geometric_defect_and_coercivity_on_the_native_orbit
    (H : ClassificationInput (M:=M) (S:=S)) (W : ℝ×Y≃H.actualOutsideOpen) (a : ℝ)
    (WC : ContMDiff (RModel.prod CutModel) STModel ∞ W)
    (A : ActualSpatialMetricAtlas Y)
    (af : ∀ q,ContMDiffOn CutModel NativeSpaceModel ∞ (A.chart q) (A.chart q).source)
    (ab : ∀ q,ContMDiffOn NativeSpaceModel CutModel ∞ (A.chart q).symm (A.chart q).target)
    (hp : ∀ q y,y∈(A.chart q).target→0<(A.metric q y).det)
    (g₀ F₀ B₀ Ω₀ : MetricField M) (m : Y→ℝ) (S₀ : Y→ActualPairSlot)
    (mass : ∀q,(S₀ q).m=m q)
    (scalars : ∀ q,let e:=A.chart q; let y:=e q
      ContinuousAt ((fun w=>(S₀ w).p)∘e.symm) y ∧ ContinuousAt ((fun w=>(S₀ w).n)∘e.symm) y)
    (R : ∀ q,ActualGaussOnePhysicalProductRoom A q
      (fun z=>(restMassActualProductChartRead W (A.chart q) a z).val) g₀ F₀ B₀ Ω₀ m (S₀ q)) :
    Continuous (fun q=>defectQuadratic (S₀ q)) ∧ Continuous (fun q=>commonDefectWeight (S₀ q)) := by
  apply actual_Gauss_the_same_original_measured_defect_and_its_coercivity_are_continuous_from_only_the_local_physical_rooms_about_their_own_marked_points A S₀
  · intro q e y
    have eq : (fun x=>(S₀ x).m)=m:=funext mass
    rw [eq]
    exact ⟨(scalars q).1,(scalars q).2,
      actual_Gauss_a_fixed_true_room_pays_the_same_original_mass_at_its_marked_point A q _ g₀ F₀ B₀ Ω₀ m _ (R q)⟩
  intro p ep
  let τ:=restTimeWrittenSlice 0
  let I (q : Y) := τ (A.chart q q)
  let Dp:= (R p).roomDomain ∩ {z:E | 0<(restMassPhysicalSpatialBlock (R p).g z).det}
  let V:=τ ⁻¹' Dp
  let K (y : SpaceModel) := actualGaussCorrectedNativeTimeShape (R p).g (R p).C (τ y)
  let Ω (y : SpaceModel) := (R p).C (τ y)
  let E₁ (y : SpaceModel) := actualGaussCovariantNormalOneForm ((R p).F (τ y)) (restMassTrueGraphNormal (R p).g (τ y)).ofLp
  let B₁ (y : SpaceModel) := actualGaussCovariantNormalOneForm ((R p).B (τ y)) (restMassTrueGraphNormal (R p).g (τ y)).ofLp
  have τc : ContDiff ℝ ∞ τ:=contDiff_const.add restSpatialToSpaceTime.contDiff
  have Dc : ContinuousOn (fun z=>(restMassPhysicalSpatialBlock (R p).g z).det) (R p).roomDomain := by
    intro z hz
    have D := actual_spin_real_matrix_det_smooth (restMassPhysicalSpatialBlock (R p).g) z
      (fun i j=>((R p).gSmooth i.succ j.succ).contDiffAt ((R p).openRoom.mem_nhds hz))
    exact D.continuousAt.continuousWithinAt
  have Do : IsOpen Dp := Dc.isOpen_inter_preimage (R p).openRoom isOpen_Ioi
  have Vo : IsOpen V := Do.preimage τc.continuous
  have pV : ep p∈V := by
    refine ⟨(R p).mark,?_⟩
    change 0 < (restMassPhysicalSpatialBlock (R p).g (restTimeWrittenSlice 0 (ep p))).det
    rw [←(R p).roomGram (ep p) (R p).mark]
    exact hp p _ (ep.map_source (A.memSource p))
  have subV : V⊆ep.target := by
    intro y hy
    have t := (R p).within hy.1
    change restActualGraphProjection (τ y)∈ep.target at t
    rwa [rest_actual_graph_projection_slice] at t
  have Vmap : MapsTo τ V Dp := fun _ hy=>hy
  have smooth := actual_Gauss_the_corrected_native_shape_and_true_normal_one_forms_are_smooth_on_the_same_physical_source_room Dp Do
    (R p).g (R p).F (R p).B (R p).C (fun i j=>((R p).gSmooth i j).mono inter_subset_left)
    (fun z hz=>(R p).lorentz z hz.1) (fun _ hz=>hz.2)
    (fun i j=>((R p).CSmooth i j).mono inter_subset_left) (fun i j=>((R p).FSmooth i j).mono inter_subset_left)
    (fun i j=>((R p).BSmooth i j).mono inter_subset_left)
  refine ⟨V,K,Ω,E₁,B₁,Vo,pV,subV,fun y hy=>isUnit_iff_ne_zero.mpr (hp p y (subV hy)).ne',?_,?_,?_,?_,?_⟩
  · exact fun i j=>(smooth.1 i j).comp τc.contDiffOn Vmap
  · exact fun i j=>((R p).CSmooth i j).comp τc.contDiffOn (fun _ hy=>hy.1)
  · exact fun i=>(smooth.2.1 i).comp τc.contDiffOn Vmap
  · exact fun i=>(smooth.2.2 i).comp τc.contDiffOn Vmap
  intro y hy
  let q:=ep.symm y
  let eq:=A.chart q
  let z:=I q
  let f:=restMassActualNativeProductRechart eq ep
  let U:=restMassActualNativeProductRechartDomain eq ep
  have qsrc : q∈ep.source := ep.map_target (subV hy)
  have xq : q∈eq.source := A.memSource q
  have zz : restActualGraphProjection z=eq q := rest_actual_graph_projection_slice 0 (eq q)
  have zu : z∈U := by
    change restActualGraphProjection z∈eq.target∩eq.symm ⁻¹' ep.source
    rw [zz]
    refine ⟨eq.map_source xq,?_⟩
    change eq.symm (eq q) ∈ ep.source
    rwa [eq.left_inv xq]
  have py : f z=τ y := by
    change restTimeWrittenSlice (z 0) (ep (eq.symm (restActualGraphProjection z)))=τ y
    have t0 : z 0=0 := (rest_time_written_slice_reads 0 (eq q) (0:Ix3)).1
    rw [t0,zz,eq.left_inv xq,ep.right_inv (subV hy)]
  obtain ⟨uo,_,_,fc,clock,_,pull⟩ :=
    rest_mass_actual_true_product_rechart_clock_and_tensor W eq ep a WC (ab q) (af p) (ab p)
  have fd := (fc z zu).contDiffAt (uo.mem_nhds zu)
  have fx : f z∈(R p).roomDomain:=py.symm ▸ hy.1
  have ox : z∈(R q).roomDomain:=(R q).mark
  have localPull (B : MetricField M) (G G' : Cov2)
      (r : EqOn (restMassActualNativeSpacetimeTensorPull
        (fun w=>(restMassActualProductChartRead W eq a w).val) B) G (R q).roomDomain)
      (r' : EqOn (restMassActualNativeSpacetimeTensorPull
        (fun w=>(restMassActualProductChartRead W ep a w).val) B) G' (R p).roomDomain) :
      G=ᶠ[𝓝 z]actualCoordinatePull f G' := by
    filter_upwards [uo.eventually_mem zu,(R q).openRoom.eventually_mem ox,
      fd.continuousAt ((R p).openRoom.eventually_mem fx)] with w wu wq wp
    have h := pull B wu
    rw [r wq] at h
    rw [h,actualCoordinatePull,actualCoordinatePull,r' wp]
  have ge := localPull g₀ (R q).g (R p).g (R q).metric (R p).metric
  have fe := (localPull F₀ (R q).F (R p).F (R q).electric (R p).electric).self_of_nhds
  have be := (localPull B₀ (R q).B (R p).B (R q).magnetic (R p).magnetic).self_of_nhds
  let Cp := restMassActualNativeSpacetimeTensorPull
    (fun w=>(restMassActualProductChartRead W ep a w).val) Ω₀
  have cq : (R q).C z=restMassPhysicalSpatialBlock (actualCoordinatePull f Cp) z := by
    have Q := pull Ω₀ zu
    have D := (R q).curvature ox
    change restMassPhysicalSpatialBlock
        (restMassActualNativeSpacetimeTensorPull (fun w=>(restMassActualProductChartRead W eq a w).val) Ω₀) z=(R q).C z at D
    exact D.symm.trans (congrArg (fun b : FourMatrix=>b.submatrix Fin.succ Fin.succ) Q)
  have cp : (R p).C (f z)=restMassPhysicalSpatialBlock Cp (f z) := ((R p).curvature fx).symm
  have hdq : 0<(restMassPhysicalSpatialBlock (R q).g z).det := by
    rw [←(R q).roomGram (eq q) ox]
    exact hp q _ (eq.map_source xq)
  have hdp : 0<(restMassPhysicalSpatialBlock (R p).g (f z)).det:=py.symm ▸ hy.2
  have gj : MetricJetAt (R p).g (f z) := fun i j=>(((R p).gSmooth i j).contDiffAt
    ((R p).openRoom.mem_nhds fx)).differentiableAt (by simp)
  obtain ⟨gr,kr,er,br,cr⟩ := actual_Gauss_two_true_rooms_compare_the_whole_pre_rigidity_shape_and_both_original_normal_fields_using_their_one_physical_change
    (R q).g (R p).g (R p).F (R p).B Cp f z (fd.of_le (by simp)) ((R q).connection _ ox) ((R p).connection _ fx)
    ((R q).lorentz _ ox) ((R p).lorentz _ fx) hdq hdp gj ge clock
    (actual_Gauss_the_real_native_same_product_transition_preserves_the_entire_time_column eq ep z (fd.differentiableAt (by simp)))
  have kh : actualGaussCorrectedNativeTimeShape (R q).g (R q).C z=
      (actualGaussPhysicalChangeBasis f z).transpose*actualGaussCorrectedNativeTimeShape (R p).g (R p).C (f z)*
        actualGaussPhysicalChangeBasis f z := by
    simpa only [actualGaussCorrectedNativeTimeShape,←cq,←cp] using kr
  obtain ⟨L,ln,ks,es,bs,cs⟩:=(R q).atMark
  exact actual_Gauss_one_true_physical_coordinate_change_transfers_every_chosen_slot_to_the_same_fixed_covariant_defect_without_choosing_a_frame_germ
    (S₀ q) (A.metric p y) (K y) (Ω y) (restMassPhysicalSpatialBlock (R q).g z)
    (actualGaussCorrectedNativeTimeShape (R q).g (R q).C z) ((R q).C z) (actualGaussPhysicalChangeBasis f z) L
    (E₁ y) (B₁ y)
    (actualGaussCovariantNormalOneForm ((R q).F z) (restMassTrueGraphNormal (R q).g z).ofLp)
    (actualGaussCovariantNormalOneForm ((R q).B z) (restMassTrueGraphNormal (R q).g z).ofLp)
    (isUnit_iff_ne_zero.mpr (hp p y (subV hy)).ne')
    (by rw [(R p).roomGram y hy.1]; simpa only [py] using gr)
    (by simpa only [py,K] using kh)
    (by change _ = _ * (R p).C (τ y) * _; rw [←py,cp]; simpa only [←cq] using cr)
    (by simpa only [←fe,py,E₁] using er)
    (by simpa only [←be,py,B₁] using br)
    ln ((R p).skew (τ y) hy.1) ks es bs cs

#print axioms actual_Gauss_the_same_genuine_stationary_product_and_its_original_rooms_force_one_continuous_geometric_defect_and_coercivity_on_the_native_orbit
end
end EMClassification.Tod3.SpinEnd

