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
theorem ClassificationInput.other_end_actual_one_fixed_IVP_excludes_past_radial_return_from_each_moving_old_cut_edge
    (H : ClassificationInput (M:=M) (S:=S)) (p : M)
    (A : ActualChartIVP (coordTensor H.g p) (extChartAt STModel p).target (extChartAt STModel p p))
    (edge : M) (hx : edge∈(extChartAt STModel p).source)
    (he : edge∈closure (range H.cut.inclusion)) (heD : edge∉H.outside)
    (N : TVec edge) (hN : H.g edge N N=0) (hPast : 0<H.g edge N (H.timeDirection edge))
    (ε : ℝ) (hε : 0<ε)
    (hSmall : ∀ r∈Icc (-ε) ε,((extChartAt STModel p) edge,r • chartForward p edge N)∈A.domain) :
    ∀ r∈Ioc (0:ℝ) ε, H.actualExpBase (edge,r • N)∉range H.cut.inclusion∩H.outside := by
  let e := extChartAt STModel p
  let z := e edge
  let O := e.target
  let W := chartForward p edge N
  have hBack : e.symm z=edge := e.left_inv hx
  have hG := actualWritten_regularSpray H.g H.g_smooth H.lorentz p (Subset.refl O)
  obtain ⟨q,hq0,hq,hRead⟩ :=
    H.actual_canonical_radial_exp_real_normal p A (Subset.refl O) hG z W ε hε hSmall
  intro r hr h
  obtain ⟨⟨x,hxE⟩,hXD⟩ := h
  have hR : Icc (0:ℝ) r ⊆ Icc (-ε) ε :=
    Icc_subset_Icc (neg_nonpos.mpr hε.le) hr.2
  have hqR : TrueGeodesicArc (coordTensor H.g p) O q (Icc 0 r) :=
    fun t ht => hq t (hR ht)
  have hwrite : H.actualExpBase (e.symm z,r • mfderiv STModel STModel e.symm z W) =
      H.actualExpBase (edge,r • N) := by
    have hV : mfderiv STModel STModel e.symm z W = N :=
      chartBackward_forward p edge hx N
    exact congrArg H.actualExpBase (Prod.ext hBack (congrArg (fun v : SpaceTimeModel => r • v) hV))
  have hE0 : chartB (coordTensor H.g p) (q 0).1 (q 0).2 (q 0).2 = 0 := by
    rw [hq0]
    exact (chartB_read_right H.g p edge hx W N).trans
      ((congrArg (fun v => H.g edge v N) (chartBackward_forward p edge hx N)).trans hN)
  have hP0 : 0 < chartB (coordTensor H.g p) (q 0).1 (q 0).2
      (writtenTime H.timeDirection p (q 0).1) := by
    rw [hq0,chartB_read_time H.g H.timeDirection p edge hx]
    rwa [chartBackward_forward p edge hx N]
  have hP := H.original_radial_null_past_from_initial_past p (Subset.refl O) q hr.1.le
    hqR hE0 hP0 r (right_mem_Icc.mpr hr.1.le)
  obtain ⟨hs,hy⟩ := hRead r (hR (right_mem_Icc.mpr hr.1.le))
  change H.actualExpBase (e.symm z,r • mfderiv STModel STModel e.symm z W) ∈ e.source at hs
  change e (H.actualExpBase (e.symm z,r • mfderiv STModel STModel e.symm z W)) = (q r).1 at hy
  rw [hwrite,← hxE] at hs hy
  have he' : e.symm (q 0).1 = edge := by rw [hq0]; exact hBack
  exact H.original_inward_radial_arc_excludes_cut p (isOpen_extChartAt_target p)
    (Subset.refl O) q hr.1 hqR (he'.symm ▸ he) (he'.symm ▸ heD) hE0 hP0 hP
    x hy.symm hs (hxE ▸ hXD)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_one_fixed_IVP_excludes_past_radial_return_from_each_moving_old_cut_edge