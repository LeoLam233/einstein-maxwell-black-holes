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

/-- For each original edge point and past null transverse direction,
the canonical inward exponential ray is disjoint from the actual
cut inside the exterior for some positive physical radius. -/
theorem ClassificationInput.original_edge_canonical_past_null_ray_forbidden
    (H : ClassificationInput (M:=M) (S:=S)) (edge : M)
    (he : edge ∈ closure (range H.cut.inclusion)) (heD : edge ∉ H.outside)
    (N : TVec edge) (hN : H.g edge N N = 0)
    (hPast : 0 < H.g edge N (H.timeDirection edge)) :
    ∃ ε > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) ε,
      H.actualExpBase (edge,r • N) ∉ range H.cut.inclusion ∩ H.outside := by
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
  intro r hr h
  obtain ⟨⟨x,hxE⟩,hXD⟩ := h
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
  have hP := H.original_radial_null_past_from_initial_past edge (Subset.refl O) q hr.1.le
    hqR hE0 hP0 r (right_mem_Icc.mpr hr.1.le)
  obtain ⟨hs,hy⟩ := hRead r (hR (right_mem_Icc.mpr hr.1.le))
  change H.actualExpBase (e.symm z,r • mfderiv STModel STModel e.symm z W) ∈ e.source at hs
  change e (H.actualExpBase (e.symm z,r • mfderiv STModel STModel e.symm z W)) = (q r).1 at hy
  rw [hwrite,← hxE] at hs hy
  have he' : e.symm (q 0).1 = edge := by rw [hq0]; exact hBack
  exact H.original_inward_radial_arc_excludes_cut edge (isOpen_extChartAt_target edge)
    (Subset.refl O) q hr.1 hqR (he'.symm ▸ he) (he'.symm ▸ heD) hE0 hP0 hP
    x hy.symm hs (hxE ▸ hXD)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.original_edge_canonical_past_null_ray_forbidden