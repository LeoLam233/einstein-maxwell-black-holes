import C30RSeatEndsTheGenuineNamedGaussianFlightOnAPartlyUnattainedEndPaysAllBalancedMetricAndFaradayRemaindersOnTheSameOriginalNormalsBeforeAnyVertexIsIdentifiedWithSpacetimeR2
open Set Filter Function Metric TopologicalSpace
open scoped ContDiff Topology Manifold
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 WedgeEdge Tod3.ChartCovariance Tod3.RestHarmonic
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "Y" => ℝ×ℝ
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold 𝓘(ℝ,Y) ∞ C]

private theorem scaleColumns(a:ℝ)(i:Ix4):gncActualFourQuadrantBoostCL a (eAxis i)=actualFaceBoostScalar a i • eAxis i:=by
 have e:=gnc_actual_four_quadrant_boost_true_derivative_normal_eigenvalues a 0
 rw [(gnc_actual_four_quadrant_boost_has_true_fderiv a 0).fderiv] at e
 fin_cases i
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using e.1
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using e.2.1
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using e.2.2.1
 · simpa [actualFaceBoostScalar,actualFaceBoostExponent] using e.2.2.2

/-- One-sided isometric equivariance is required only between genuine
positive events.  The arbitrary smooth extension is used solely to
read the derivatives from that side and is not assumed equivariant
away from it.  The zero mark need not be a point of spacetime. -/
theorem the_actual_physical_return_on_the_true_open_wedge_of_an_arbitrary_final_material_writer_controls_both_tensors_to_every_native_order_in_its_same_real_coordinates
 (H:ClassificationInput (M:=M) (S:=S))(X:E→M)(time κ a:ℝ)(gt:1<a)
 (O:Opens E)(G F:Cov2)
 (smooth:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) O ∧ ContDiffOn ℝ ∞ (fun z=>F z i j) O)
 (physical:∀z∈O,0<z 0→0<z 1→PhysicalRegularAt X z ∧
    G z=restMassActualNativeSpacetimeTensorPull X H.g z ∧ F z=restMassActualNativeSpacetimeTensorPull X H.F z)
 (motion:∀z∈O,gncActualFourQuadrantBoostCL a z∈O→0<z 0→0<z 1→
      X (gncActualFourQuadrantBoostCL a z)=H.flow.eval time (X z))
 (K:Set E)(kc:IsCompact K)(sub:K⊆O)(axis:∀y∈K,y 0=0 ∧ y 1=0):
 ∃w>0,(∀y∈K,∀t∈Icc (0:ℝ) w,y+t • (eAxis 0+eAxis 1)∈O) ∧
 originalChargedAllOrderDiagonalPrices κ G K w ∧ originalChargedAllOrderDiagonalPrices κ F K w:=by
 have ap:0<a:=zero_lt_one.trans gt
 let B:=gncActualFourQuadrantBoostCL a
 let V:Set E:=(O:Set E)∩B ⁻¹' (O:Set E)
 have vo:IsOpen V:=O.isOpen.inter (O.isOpen.preimage B.continuous)
 have pos(z:E):let q:=B z; q 0=a*z 0 ∧ q 1=z 1/a ∧ q 2=z 2 ∧ q 3=z 3:=by
   rw [show B z=gncActualFourQuadrantBoost a z from gnc_actual_four_quadrant_boost_is_same_linear_map a z]
   exact gnc_actual_four_quadrant_boost_reads_all_coordinates a z
 have goodPos(z:E)(ha:0<z 0)(hb:0<z 1):0<B z 0 ∧ 0<B z 1:=by
   obtain ⟨p,q,_,_⟩:=pos z
   exact ⟨p.symm ▸ mul_pos ap ha,q.symm ▸ div_pos hb ap⟩
 have left(z:E)(zv:z∈V)(ha:0<z 0)(hb:0<z 1):PhysicalRegularAt X (B z) ∧ PhysicalRegularAt X z:=
   ⟨(physical _ zv.2 (goodPos z ha hb).1 (goodPos z ha hb).2).1,(physical z zv.1 ha hb).1⟩
 have raw(z:E)(zv:z∈V)(ha:0<z 0)(hb:0<z 1):
   G (B z)=restMassActualNativeSpacetimeTensorPull X H.g (B z) ∧ F (B z)=restMassActualNativeSpacetimeTensorPull X H.F (B z) ∧
   G z=restMassActualNativeSpacetimeTensorPull X H.g z ∧ F z=restMassActualNativeSpacetimeTensorPull X H.F z:=by
   obtain ⟨_,g,f⟩:=physical _ zv.2 (goodPos z ha hb).1 (goodPos z ha hb).2
   exact ⟨g,f,(physical z zv.1 ha hb).2⟩
 have step(z:E)(zv:z∈V)(ha:0<z 0)(hb:0<z 1):X (B z)=H.flow.eval time (X z):=motion z zv.1 zv.2 ha hb
 have good(y:E)(hy:y∈K):0≤y 0 ∧ 0≤y 1 ∧ B y=y:=by
   obtain ⟨h₀,h₁⟩:=axis y hy
   exact ⟨ge_of_eq h₀,ge_of_eq h₁,(gnc_actual_four_quadrant_boost_is_same_linear_map a y).trans (gnc_actual_four_quadrant_boost_fixes_whole_label_axis a y h₀ h₁)⟩
 have inv(y:E)(hy:y∈K)(u v:Ix4):∀ᶠ z in 𝓝 y,0<z 0→0<z 1→
   G z u v=actualFaceBoostScalar a u*actualFaceBoostScalar a v*G (B z) u v ∧
   F z u v=actualFaceBoostScalar a u*actualFaceBoostScalar a v*F (B z) u v:=by
   have yv:y∈V:=⟨sub hy,show B y∈O by rw [(good y hy).2.2];exact sub hy⟩
   filter_upwards [vo.mem_nhds yv] with z zv
   intro ha hb
   have ct(p:E)(hp:p∈O)(j k:Ix4):=
     And.intro (((smooth j k).1.contDiffAt (O.isOpen.mem_nhds hp)).continuousAt)
       (((smooth j k).2.contDiffAt (O.isOpen.mem_nhds hp)).continuousAt)
   have pr:=the_same_true_stationary_quadrant_identification_transports_both_completed_physical_tensors_to_the_entire_closed_corner_without_placing_its_origin_in_M
     H time V vo X X B G F G F left step raw (fun _ _=>B.contDiff.contDiffAt)
     z zv ha.le hb.le (ct _ zv.2) (ct _ zv.1) (eAxis u) (eAxis v)
   have tensorRow(g:Cov2)(h:immersionMetric g B z (eAxis u) (eAxis v)=chartB g z (eAxis u) (eAxis v)):
      g z u v=actualFaceBoostScalar a u*actualFaceBoostScalar a v*g (B z) u v:=by
     change chartB g (B z) (fderiv ℝ B z (eAxis u)) (fderiv ℝ B z (eAxis v))=_ at h
     rw [B.fderiv,scaleColumns,scaleColumns] at h
     simp only [map_smul,_root_.smul_apply,smul_eq_mul,chartB_axes] at h
     rw [←h];ring
   exact ⟨tensorRow _ pr.1,tensorRow _ pr.2⟩
 obtain ⟨d,dp,dsub⟩:=kc.exists_cthickening_subset_open O.isOpen sub
 let h:=eAxis 0+eAxis 1
 let w:=d/(‖h‖+1)
 have den:0<‖h‖+1:=by positivity
 have wp:0<w:=div_pos dp den
 have stay(y:E)(hy:y∈K)(t:ℝ)(ht:t∈Icc 0 w):y+t • h∈O:=by
   apply dsub
   apply Metric.mem_cthickening_of_dist_le (y+t • h) y d K hy
   rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
   calc t*‖h‖≤t*(‖h‖+1):=mul_le_mul_of_nonneg_left (by linarith) ht.1
        _≤d:=(le_div_iff₀ den).mp ht.2
 refine ⟨w,wp,stay,?_,?_⟩
 · intro I u v
   exact the_material_one_sided_stationary_law_itself_pays_the_sharp_quadratic_and_linear_estimates_after_every_native_coframe_word_up_to_a_missing_original_origin κ a gt O K kc w wp G
     (fun j k=>(smooth j k).1) good stay (fun y hy j k=>(inv y hy j k).mono (fun z hz ha hb=>(hz ha hb).1)) I u v
 · intro I u v
   exact the_material_one_sided_stationary_law_itself_pays_the_sharp_quadratic_and_linear_estimates_after_every_native_coframe_word_up_to_a_missing_original_origin κ a gt O K kc w wp F
     (fun j k=>(smooth j k).2) good stay (fun y hy j k=>(inv y hy j k).mono (fun z hz ha hb=>(hz ha hb).2)) I u v
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_physical_return_on_the_true_open_wedge_of_an_arbitrary_final_material_writer_controls_both_tensors_to_every_native_order_in_its_same_real_coordinates
