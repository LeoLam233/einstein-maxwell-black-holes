import C30RSeatEndsTheExactExtremeSharpMetricAtEveryActualAngularMarkHasTheNativeRankOneScreenAndPositiveCommonDilatonOfItsLiteralLimitingErnstTripleR4
namespace EMClassification.C30RSeatEnds
open Set Function Matrix Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.Recovery Filter Topology Tod3.StationaryTransform Tod3.StationaryRicci Tod4
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "E₈" => (Fin 8→ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]



local notation "Book" => (OriginalSharpSpacetimeReadingIndex→ℝ)
def writtenOriginalSignedSharpBook (G:Cov2)(v:E→E)(a b ψ:E→ℝ)(p:ℝ×E):Book:=
 originalSharpSpacetimeReadingBook p.1 (G p.2) (v p.2) (a p.2) (b p.2) (ψ p.2)

theorem the_whole_parameter_deformation_of_every_smooth_physical_signed_field_book_is_jointly_regular_on_one_fixed_neighborhood_of_a_nonpositive_stationary_origin
 (G:Cov2)(v:E→E)(a b ψ:E→ℝ)(U:Set E)(uo:IsOpen U)(x:E)(xu:x∈U)
 (gs:∀i j:Ix4,ContDiffOn ℝ ∞ (fun z=>G z i j) U)(vs:ContDiffOn ℝ ∞ v U)
 (as_:ContDiffOn ℝ ∞ a U)(bs:ContDiffOn ℝ ∞ b U)(ps:ContDiffOn ℝ ∞ ψ U)
 (station: -(chartB G x (v x) (v x))≤0):
 let B:=writtenOriginalSignedSharpBook G v a b ψ
 ∃O:Set E,IsOpen O ∧ x∈O ∧ O⊆U ∧
 ∀s∈Icc (0:ℝ) 1,∀z∈O,∀i j:Ix4,
 let p:=originalSharpSpacetimeBookEight i j (B (s,z))
 0<actualSharpEightQ p ∧ 0<actualSharpEightD p ∧
 ContDiffAt ℝ ∞ (fun u:ℝ×E=>actualSharpEightValue (originalSharpSpacetimeBookEight i j (B u))) (s,z):=by
 classical
 intro B
 let W:=(univ:Set ℝ)×ˢU
 have wo:IsOpen W:=isOpen_univ.prod uo
 have rt:MapsTo (Prod.snd:ℝ×E→E) W U:=fun _ h=>h.2
 have sb:ContDiffOn ℝ ∞ B W:=by
   apply contDiffOn_pi.mpr
   intro k
   rcases k with _|k
   · exact contDiff_fst.contDiffOn
   rcases k with xy|k
   · exact (gs xy.1 xy.2).comp contDiff_snd.contDiffOn rt
   rcases k with i|i
   · exact (axisRead i).contDiff.contDiffOn.comp (vs.comp contDiff_snd.contDiffOn rt) (mapsTo_univ _ _)
   · fin_cases i <;>first | exact as_.comp contDiff_snd.contDiffOn rt | exact bs.comp contDiff_snd.contDiffOn rt | exact ps.comp contDiff_snd.contDiffOn rt
 let f:=fun z=>originalSharpSpacetimeBookStationaryNorm (B (0,z))
 have ns:ContDiff ℝ ∞ originalSharpSpacetimeBookStationaryNorm:=(the_original_physical_metric_row_and_norm_are_smooth_finite_functions_of_all_the_actual_stationary_and_metric_slots 0 0).1
 have sf:ContDiffOn ℝ ∞ f U:=ns.contDiffOn.comp
    (sb.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz=>⟨mem_univ _,hz⟩)) (mapsTo_univ _ _)
 have fx:f x= -(chartB G x (v x) (v x)):=the_true_field_book_stationary_square_of_any_limiting_matrix_is_its_actual_bilinear_value_on_the_same_written_velocity 0 G x (v x) (a x) (b x) (ψ x)
 let O:=U∩f ⁻¹' Iio (1/2:ℝ)
 refine ⟨O,sf.continuousOn.isOpen_inter_preimage uo isOpen_Iio,⟨xu,?_⟩,inter_subset_left,?_⟩
 · change f x<1/2;rw [fx];linarith only [station]
 intro s st z hz i j p
 have fval:p 1=f z:=rfl
 obtain ⟨op,clean,body⟩:=actual_sharp_eight_physical_readings_are_smooth_on_their_true_positive_parameter_room
 have fit:p∈actualSharpEightOpen:=body p st (by rw [fval];exact hz.2.le)
 refine ⟨fit.2.1,fit.2.2,?_⟩
 have atB:ContDiffAt ℝ ∞ B (s,z):=sb.contDiffAt (wo.mem_nhds ⟨mem_univ _,hz.1⟩)
 have rs:ContDiff ℝ ∞ (originalSharpSpacetimeBookEight i j):=(the_original_physical_metric_row_and_norm_are_smooth_finite_functions_of_all_the_actual_stationary_and_metric_slots i j).2
 exact (clean.contDiffAt (op.mem_nhds fit)).comp (s,z) (rs.contDiffAt.comp (s,z) atB)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_whole_parameter_deformation_of_every_smooth_physical_signed_field_book_is_jointly_regular_on_one_fixed_neighborhood_of_a_nonpositive_stationary_origin
