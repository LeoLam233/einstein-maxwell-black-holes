import C30RSeatSpin.OriginalPhysicalTheSameOldUnitNormalPaysItsFiniteLinearLapseFromTheActualSpacetimeJacobianAndInducedGramR3
import integration_tod3.RestActualNativeADMBookFullWindows

/-! The old Jacobi lapse used for positive mass is computed on arbitrary
genuine smooth end rooms, not just at the center coordinates chosen
in the native ADM book. Transferring the original graph's actual normal
in the common clock makes the local determinant ratio the global N. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Function MeasureTheory Matrix Tod4 SpinClifford StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6800

private theorem old_graph_native_pair_matches_the_literal_four_covariant_slots
    (G : Cov2) (z a b : SpaceTimeModel) :
    frameTwoEval (G z) a.ofLp b.ofLp=chartB G z a b := by
  rw [chartB_eval]
  simp only [frameTwoEval,dotProduct,Matrix.mulVec,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>?_))
  ring

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  {H : ClassificationInput (M:=M) (S:=S)} {τ : ℝ}
local notation "Q" => OrbitSpace H.flow H.outside
local notation "E" => SpaceTimeModel

/-- The same lapse is read at the same physical point, using the same
old graph product and its true normalized stationary time. No second
old lapse or even a full Jacobi window for the new end chart is used. -/
theorem the_same_measured_old_Jacobi_lapse_has_its_exact_volume_ratio_in_every_actual_smooth_end_chart_of_that_graph
    (D : RestActualOriginalPhysicalEndReceipt H τ) {u : Q→ℝ}
    {a : OpenPartialHomeomorph Q SpaceModel} (Ka : RestMassActualOneGraphNativeADMBook H τ D u a)
    (tag : Ka.hasNativeWindows)
    (e : OpenPartialHomeomorph Q SpaceModel) (q : Q) (qe : q∈e.source) :
    letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
    let X := restMassActualOriginalGraphGlobalProduct D.product u
    let write := fun w:E=>(restMassActualProductChartRead X e D.a⁻¹ w).val
    let G := restMassActualNativeSpacetimeTensorPull write H.g
    let z := restTimeWrittenSlice 0 (e q)
    ContMDiff CutModel RModel ∞ u →
    ContMDiffOn NativeSpaceModel CutModel ∞ e.symm e.target →
    (G z).det≠0 →
    ∃n:E,(∀w:E,chartB G z n w= -(Ka.N q)*w 0) ∧
      chartB G z n n= -1 ∧
      (restMassPhysicalSpatialBlock G z).det*(Ka.N q)^2= -(G z).det := by
  letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  intro X write G z uc ei nondeg
  let k := Ka.atlas.chart q
  let C := Ka.foliation q
  let y := restTimeWrittenSlice 0 (k q)
  let V := restMassActualNativeProductRechartDomain e k
  let f := restMassActualNativeProductRechart e k
  let j' : E→M := fun w=>(restMassActualProductChartRead X k D.a⁻¹ w).val
  have WC : ContMDiff (RModel.prod CutModel) STModel ∞ X :=
    (rest_mass_actual_original_graph_global_product_smooth_both_ways
      D.product u uc D.productSmooth D.productInverseSmooth).1
  obtain ⟨Vo,_,_,fc,clock,_,tensor⟩ :=
    rest_mass_actual_true_product_rechart_clock_and_tensor X e k D.a⁻¹ WC ei
      (Ka.smoothCharts.1 q) (Ka.smoothCharts.2 q)
  have kq : q∈k.source := Ka.atlas.memSource q
  have key : restActualGraphProjection z=e q := rest_actual_graph_projection_slice _ _
  have zv : z∈V := by
    change restActualGraphProjection z∈e.target ∧ e.symm (restActualGraphProjection z)∈k.source
    rw [key,e.left_inv qe]
    exact ⟨e.map_source qe,kq⟩
  have fy : f z=y := by
    change restTimeWrittenSlice (z 0) (k (e.symm (restActualGraphProjection z)))=_
    rw [key,e.left_inv qe,(rest_time_written_slice_reads 0 (e q) (0:Ix3)).1]
  have yt : restActualGraphProjection (f z)∈k.target := by
    rw [fy,rest_actual_graph_projection_slice]
    exact k.map_source kq
  obtain ⟨zero,oldRead,_,_,dom,_⟩ := tag q
  have inRoom : f z∈C.U := by rw [dom]; exact yt
  have readY : C.W.lapse (f z)=Ka.N q := by
    have a := C.nReads (k.map_source kq)
    change Ka.N (k.symm (k q))=C.W.lapse (restTimeWrittenSlice C.τ (k q)) at a
    rw [k.left_inv kq,zero] at a
    exact (congrArg C.W.lapse fy).trans a.symm
  have mY : C.W.metric (f z)=restMassActualNativeSpacetimeTensorPull j' H.g (f z) := oldRead yt
  have Gpull : G z=actualCoordinatePull f C.W.metric z := by
    have p := tensor H.g zv
    change G z=actualCoordinatePull f (restMassActualNativeSpacetimeTensorPull j' H.g) z at p
    exact p.trans (congrArg (fun A : Matrix Ix4 Ix4 ℝ=>(actualChartJacobian f z).transpose*A*actualChartJacobian f z) mY.symm)
  have fD : DifferentiableAt ℝ f z := ((fc z zv).contDiffAt (Vo.mem_nhds zv)).differentiableAt (by simp)
  let L := fderiv ℝ f z
  have onto : Function.Surjective L :=
    rest_mass_actual_lorentz_pull_forces_actual_coordinate_surjectivity C.W.metric G f z fD Gpull nondeg
  obtain ⟨n,normal⟩ := onto (C.W.normal (f z))
  have pair (a b:E) : chartB G z a b=chartB C.W.metric (f z) (L a) (L b) := by
    have p := rest_mass_actual_coordinate_pull_reads_arbitrary_tangent_slots f C.W.metric z fD a b
    simp only [chartB_eval] at p ⊢
    rw [Gpull]
    exact p
  have lj (w:E) : L w 0=w 0 :=
    rest_mass_actual_first_slot_of_same_clock_jacobian f z fD (Filter.Eventually.of_forall clock) w
  have low (w:E) : chartB G z n w= -(Ka.N q)*w 0 := by
    rw [pair,normal,←readY,←lj w]
    exact rest_mass_foliation_normal_covector_reads_time C.W.metric C.W.normal C.W.lapse
      (f z) (L w) (C.W.lower (f z) inRoom)
  have unit : chartB G z n n= -1 := by rw [pair,normal]; exact C.W.unit (f z) inRoom
  have symmetric : (G z).transpose=G z := by
    ext i j
    change H.g (write z) (mfderiv NativeSpaceTimeModel STModel write z (eAxis j))
      (mfderiv NativeSpaceTimeModel STModel write z (eAxis i))=
      H.g (write z) (mfderiv NativeSpaceTimeModel STModel write z (eAxis i))
      (mfderiv NativeSpaceTimeModel STModel write z (eAxis j))
    exact H.norm_original_g_is_symmetric_at_physical_tangents _ _ _
  have N0 : chartB G z n (eAxis 0)= -(Ka.N q) := by
    rw [low]
    change -(Ka.N q)*(1:ℝ)= -(Ka.N q)
    exact mul_one _
  have Nspace (i:Ix3) : chartB G z n (eAxis i.succ)=0 := by
    rw [low]
    change -(Ka.N q)*(if (0:Ix4)=i.succ then 1 else 0)=0
    rw [if_neg (Fin.succ_ne_zero i).symm,mul_zero]
  have paid :=
    the_same_unit_graph_normal_and_its_true_stationary_vector_read_the_exact_spacetime_to_induced_Gram_determinant_balance
      (G z) n.ofLp (eAxis 0).ofLp symmetric (isUnit_iff_ne_zero.mpr nondeg)
      ((old_graph_native_pair_matches_the_literal_four_covariant_slots G z n n).trans unit)
      (fun i=>(old_graph_native_pair_matches_the_literal_four_covariant_slots G z n (eAxis i.succ)).trans (Nspace i))
  rw [old_graph_native_pair_matches_the_literal_four_covariant_slots G z n (eAxis 0),N0,neg_sq] at paid
  change (restMassPhysicalSpatialBlock G z).det*(Ka.N q)^2= -(G z).det*(1:ℝ)^2 at paid
  exact ⟨n,low,unit,by simpa only [one_pow,mul_one] using paid⟩

#print axioms the_same_measured_old_Jacobi_lapse_has_its_exact_volume_ratio_in_every_actual_smooth_end_chart_of_that_graph
end
end EMClassification.Tod3.RestHarmonic
