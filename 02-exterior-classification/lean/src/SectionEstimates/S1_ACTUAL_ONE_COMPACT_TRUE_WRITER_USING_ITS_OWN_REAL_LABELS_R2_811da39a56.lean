import TOD4_TOD5_S1_ACTUAL_THE_SECOND_TEMPORAL_CLOCK_MARGIN_TRANSFERS_TO_ANY_REAL_PHYSICAL_PRODUCT_CHART_OF_THE_SAME_COPY_R3
import TOD4_TOD5_S1_ACTUAL_A_TRUE_SMOOTH_INVERSE_PRODUCT_PAYS_ONE_POSITIVE_DIFFERENTIAL_LOWER_PRICE_ON_ITS_OWN_COMPACT_BOX_R2
import TOD4_TOD5_S1_ACTUAL_THE_ORIGINAL_FIRST_WIDTH_OBSERVER_PAYS_THE_TRUE_COMPACT_AUXILIARY_UNIT_AND_FUTURE_ORIENTATION
namespace EMClassification.Tod4
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 10000000 in
/-- One compact receiving writer of the original copied graph
pays a strictly positive second-clock price. The constant comes
from the actual first-width observer and the true inverse of
that writer. The signed clock itself may be represented in a
different physical chart of the same copied labels. -/
theorem actualS1_from_one_true_compact_written_product_and_its_own_copied_label_clock_window_the_physical_second_clock_has_uniform_conormal
    (H : ClassificationInput (M:=M) (S:=S)) (V : (x : M)→TVec x) (Q : Set M) (π : M→M)
    (width : ActualS1FirstThickeningPhysicalWidth H Q π V)
    (VS : ∀ p z,z∈(extChartAt STModel p).target→ContDiffAt ℝ ∞ (writtenTime V p) z)
    (F : OpenPartialHomeomorph ActualS1NativeProductModel SpaceTimeModel)
    (O K : Set ActualS1NativeProductModel) (OO : IsOpen O)
    (KC : IsCompact K) (KO : K⊆O) (OS : O⊆F.source)
    (FS : ContDiffOn ℝ ∞ F O)
    (Inv : ∀ q∈K,ContDiffAt ℝ ∞ F.symm (F q))
    (p m : M) (Y : Set M) (YO : IsOpen Y) (τ : M→ℝ)
    (τS : ContMDiffOn STModel RModel ∞ τ Y)
    (copy : K→Q)
    (read : ∀ q : K,π (copy q).val∈Y∩(extChartAt STModel p).source∩(extChartAt STModel m).source ∧
      F q.val=extChartAt STModel p (π (copy q).val)) :
    let g := actualS1NativeProductMetric (coordTensor H.g p) F
    let z := fun q : K=>extChartAt STModel m (π (copy q).val)
    let d := τ∘(extChartAt STModel m).symm
    let a := H.actualS1AuxiliaryWrittenMetric V m
    let h := coordTensor H.g m
    let n := writtenTime V m
    let w := ((d∘H.rechart p m)∘F)
    (∀ (q : K) (u : SpaceTimeModel),chartB a (z q) u u=1→chartB h (z q) u u≤0→
      chartB h (z q) u (n (z q))≤0→(1/2:ℝ)≤fderiv ℝ d (z q) u) →
    (∀ q∈K,∀ v : ActualS1NativeProductModel,g q v v≤0→g q v (1,0)<0→
      ChartCausal (coordTensor H.g p) (writtenTime H.timeDirection p) (F q) (fderiv ℝ F q v)) →
    ∃ c>0,∀ q∈K,DifferentiableAt ℝ w q ∧
      ∀ v : ActualS1NativeProductModel,g q v v≤0→g q v (1,0)<0→c*‖v‖≤fderiv ℝ w q v := by
  intro g z d a h n w clock orient
  let L := F '' K
  have LC : IsCompact L := KC.image_of_continuousOn (FS.continuousOn.mono KO)
  have Lread (r : SpaceTimeModel) (R : r∈L) :
      ∃ x∈Q,π x∈(extChartAt STModel p).source∧r=extChartAt STModel p (π x) := by
    obtain ⟨q,Qq,rfl⟩ := R
    let q' : K := ⟨q,Qq⟩
    exact ⟨(copy q').val,(copy q').property,(read q').1.1.2,(read q').2⟩
  obtain ⟨c,c₀,aux,future⟩ :=
    actualS1_the_same_original_width_observer_owns_the_compact_native_auxiliary_unit_price_and_original_future_sign
      H V Q π width VS p L LC Lread
  obtain ⟨b,b₀,lower⟩ :=
    actualS1_a_true_native_product_with_its_own_smooth_inverse_pays_one_positive_lower_derivative_price_on_its_compact_buffer
      F O K OO KC KO OS FS Inv
  have cost : 0<Real.sqrt c*b/2 := by positivity
  refine ⟨Real.sqrt c*b/2,cost,?_⟩
  intro q Qq
  let q' : K := ⟨q,Qq⟩
  let y := π (copy q').val
  let e := extChartAt STModel m
  have yY : y∈Y := (read q').1.1.1
  have yP : y∈(extChartAt STModel p).source := (read q').1.1.2
  have yM : y∈e.source := (read q').1.2
  let U := e.target∩e.symm ⁻¹' Y
  have UO : IsOpen U :=
    (continuousOn_extChartAt_symm m).isOpen_inter_preimage (isOpen_extChartAt_target m) YO
  have inU : e y∈U := ⟨e.map_source yM,by
    change e.symm (e y)∈Y
    rw [e.left_inv yM]
    exact yY⟩
  have ds : ContDiffOn ℝ ∞ d U := contMDiffOn_iff_contDiffOn.mp
    (τS.comp ((contMDiffOn_extChartAt_symm m).mono inter_subset_left) (fun _ Z=>Z.2))
  have dD : DifferentiableAt ℝ d (e y) := (ds.contDiffAt (UO.mem_nhds inU)).differentiableAt (by simp)
  have FD := (FS.contDiffAt (OO.mem_nhds (KO Qq))).differentiableAt (by simp)
  have RE : H.rechart p m (F q)=e y := by rw [(read q').2]; exact H.rechart_val yP m
  have Rd : DifferentiableAt ℝ (H.rechart p m) (F q) := by
    rw [(read q').2]
    exact (H.rechart_iso yP yM).smooth.differentiableAt (by simp)
  have exactD : DifferentiableAt ℝ w q :=
    (((RE.symm ▸ dD : DifferentiableAt ℝ d (H.rechart p m (F q))).comp (F q) Rd)).comp q FD
  refine ⟨exactD,?_⟩
  have price := actualS1_the_same_original_second_clock_has_its_true_physical_product_margin_across_any_original_ambient_rechart
    H V p m y yP yM F q (read q').2 FD d dD c b c₀ b₀
      (aux (F q) (mem_image_of_mem _ Qq)) (lower q Qq) (clock q')
  intro v gv nf
  have orig := orient q Qq v gv nf
  exact price v gv (future (F q) (mem_image_of_mem _ Qq) _ orig).le

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_from_one_true_compact_written_product_and_its_own_copied_label_clock_window_the_physical_second_clock_has_uniform_conormal
