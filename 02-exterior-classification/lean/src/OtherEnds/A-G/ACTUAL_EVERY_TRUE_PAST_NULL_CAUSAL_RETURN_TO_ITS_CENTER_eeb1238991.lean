import TOD6_HORIZON_GENERATOR_ACTUAL_ORIGINAL_INWARD_RADIAL_EXCLUDES_CUT
import TOD6_HORIZON_GENERATOR_ACTUAL_RADIAL_PAST_SIGN_PRESERVED
import TOD6_HORIZON_GENERATOR_ACTUAL_SHORT_RADIAL_ROOM

open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- The actual past-directed radial points are causally earlier than
their center throughout one true positive affine interval. -/
theorem ClassificationInput.other_end_actual_short_past_null_exponential_is_causally_before_its_true_center
    (H : ClassificationInput (M:=M) (S:=S)) (edge : M)
    (N : TVec edge) (hN : H.g edge N N = 0)
    (hPast : 0 < H.g edge N (H.timeDirection edge)) :
    ∃ ε > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) ε,
      CausalReach H.g H.timeDirection (H.actualExpBase (edge,r • N)) edge := by
  let e := extChartAt STModel edge
  let z := e edge
  let O := e.target
  let W := chartForward edge edge N
  have hx : edge ∈ e.source := mem_extChartAt_source edge
  have hz : z ∈ O := e.map_source hx
  have hBack : e.symm z = edge := e.left_inv hx
  obtain ⟨A⟩ := actualChartIVP_exists H.g H.g_smooth H.lorentz edge O
    (isOpen_extChartAt_target edge) (Subset.refl O) z hz
  have h0 : (z,0) ∈ A.domain := A.domain_mem
  obtain ⟨ε,hε,hSmall⟩ := H.original_short_radial_room_from_zero_launch edge A z W h0
  have hG := actualWritten_regularSpray H.g H.g_smooth H.lorentz edge (Subset.refl O)
  obtain ⟨q,hq0,hq,hRead⟩ :=
    H.actual_canonical_radial_exp_real_normal edge A (Subset.refl O) hG z W ε hε hSmall
  refine ⟨ε,hε,?_⟩
  intro r hr
  have hR : Icc (0:ℝ) r ⊆ Icc (-ε) ε :=
    Icc_subset_Icc (neg_nonpos.mpr hε.le) hr.2
  have hqR : TrueGeodesicArc (coordTensor H.g edge) O q (Icc 0 r) :=
    fun t ht => hq t (hR ht)
  have hwrite : H.actualExpBase (e.symm z,r • mfderiv STModel STModel e.symm z W) =
      H.actualExpBase (edge,r • N) := by
    have hV : mfderiv STModel STModel e.symm z W = N :=
      chartBackward_forward edge edge hx N
    exact congrArg H.actualExpBase (Prod.ext hBack (congrArg (fun v : SpaceTimeModel => r • v) hV))
  have hE0 : chartB (coordTensor H.g edge) (q 0).1 (q 0).2 (q 0).2 = 0 := by
    rw [hq0]
    exact (chartB_read_right H.g edge edge hx W N).trans
      ((congrArg (fun v => H.g edge v N) (chartBackward_forward edge edge hx N)).trans hN)
  have hP0 : 0 < chartB (coordTensor H.g edge) (q 0).1 (q 0).2
      (writtenTime H.timeDirection edge (q 0).1) := by
    rw [hq0,chartB_read_time H.g H.timeDirection edge edge hx]
    rwa [chartBackward_forward edge edge hx N]
  have hC := H.actual_inward_radial_arc_reaches_edge_in_reverse edge (Subset.refl O) q hr.1 hqR hE0 hP0 r
    ⟨hr.1,le_rfl⟩
  obtain ⟨hs,hy⟩ := hRead r (hR (right_mem_Icc.mpr hr.1.le))
  change H.actualExpBase (e.symm z,r • mfderiv STModel STModel e.symm z W) ∈ e.source at hs
  change e (H.actualExpBase (e.symm z,r • mfderiv STModel STModel e.symm z W)) = (q r).1 at hy
  rw [hwrite] at hs hy
  have he' : e.symm (q 0).1=edge := by rw [hq0]; exact hBack
  have he'' : e.symm (q r).1=H.actualExpBase (edge,r • N) := by rw [←hy,e.left_inv hs]
  change CausalReach H.g H.timeDirection (e.symm (q r).1) (e.symm (q 0).1) at hC
  rwa [he',he''] at hC

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_short_past_null_exponential_is_causally_before_its_true_center
