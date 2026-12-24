import TOD6_OTHER_END_ACTUAL_C30R_THE_NATIVE_OPEN_SCREEN_HOMEOMORPHISM_OF_THE_ACTUAL_EDGE_HAS_THE_ORIGINAL_READER_AS_ITS_PARTIAL_COORDINATE_MAP_WITHOUT_CONVERTING_THE_TWO_REAL_ANGLES
import TOD6_OTHER_END_ACTUAL_C30R_A_TRUE_CENTERED_ORDINARY_PROJECTION_CHART_CAN_SHRINK_BOTH_SOURCE_AND_SCREEN_SIMULTANEOUSLY_WITHOUT_CHANGING_ITS_REAL_PHYSICAL_READER_OR_ITS_INVERSE_R2
import TOD6_OTHER_END_ACTUAL_THE_BARE_ORDINARY_PHYSICAL_HORIZON_POSSESSES_ONE_NATIVE_SCREEN_ROOM_WITH_FIXED_OPEN_ALL_ORDERS_SMOOTHNESS_TRUE_METRIC_ROWS_AND_THE_EXACT_SAME_GENERATOR_EQUIVALENCE_R6
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem OriginalNormalizedSmoothNullLeafRoom.one_genuine_native_edge_graph_produces_an_open_chart_with_its_same_physical_inverse_section_map_smooth_at_every_target_and_its_actual_spacetime_reader_smooth_at_every_source
    {H:ClassificationInput (M:=M) (S:=S)} {p:M}(A:OriginalNormalizedSmoothNullLeafRoom H p)
    {X:Type*}[TopologicalSpace X](q:X→M)(qc:Continuous q)(x:X)(qx:q x=p)
    (U:Set (ℝ×ℝ))(O:Set X)(uo:IsOpen U)(oo:IsOpen O)(i:U≃ₜO)(y₀:U)(y0:y₀.val=0)(base:(i y₀).val=x)
    (b:(ℝ×ℝ)→ℝ)(b0:b 0=0)(bs:∀ᶠ y in 𝓝 (0:ℝ×ℝ),ContDiffAt ℝ ∞ b y)
    (angle:∀y:U,(A.read (q (i y).val)).2.1=y.val)
    (physical:∀ᶠ y:U in 𝓝 y₀,q (i y).val=A.toPhysical (b y.val,(y.val,0))):
    ∃e:OpenPartialHomeomorph X (ℝ×ℝ),x∈e.source ∧ e x=0 ∧
      (∀x'∈e.source,(A.read (q x')).2.1=e x' ∧ ContMDiffAt STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) ∞ A.read (q x')) ∧
      (∀y∈e.target,ContMDiffAt 𝓘(ℝ,ℝ×ℝ) STModel ∞ (q∘e.symm) y ∧ q (e.symm y)=A.toPhysical (b y,(y,0)) ∧ ContDiffAt ℝ ∞ b y):=by
  let Y:=ℝ×ℝ
  obtain ⟨T,toS,_,xm,coord,_,back⟩:=the_original_centered_angle_patch_and_its_existing_reader_have_one_open_partial_homeomorphism_in_the_unchanged_true_ordinary_angle_plane (Homeomorph.refl Y) U O uo oo i (i y₀)
  have xt:x∈T.source:=base ▸ xm
  have z:T x=0:=(congrArg T base.symm).trans ((coord y₀).trans y0)
  let L:=fun y:Y=>(b y,(y,(0:ℝ)))
  let Q:=A.toPhysical ∘ L
  have l0:L 0=0:=Prod.ext b0 rfl
  have reg:∀ᶠ y in 𝓝 (0:Y),ContDiffAt ℝ ∞ L y:=bs.mono (fun _ h=>h.prodMk (contDiffAt_id.prodMk contDiffAt_const))
  have lt:Tendsto L (𝓝 0) (𝓝 0):=l0 ▸ reg.self_of_nhds.continuousAt.tendsto
  have sm:∀ᶠ y in 𝓝 (0:Y),ContMDiffAt 𝓘(ℝ,Y) STModel ∞ Q y:=by
    filter_upwards [reg,lt.eventually A.smooth_to] with y r t
    exact t.comp y (contMDiffAt_iff_contDiffAt.mpr r)
  have mapp:Filter.map ((↑):U→Y) (𝓝 y₀)=𝓝 (0:Y):=y0 ▸ uo.isOpenEmbedding_subtypeVal.map_nhds_eq y₀
  have same:(q∘T.symm)=ᶠ[𝓝 (0:Y)]Q:=by
    rw [←mapp];change ∀ᶠ a:U in 𝓝 y₀,q (T.symm a.val)=Q a.val
    filter_upwards [physical] with a y
    exact (congrArg q (back a)).trans y
  let a:=fun x':X=>ContMDiffAt STModel 𝓘(ℝ,OriginalGeneratorTubeParameters) ∞ A.read (q x')
  let k:=fun y:Y=>ContMDiffAt 𝓘(ℝ,Y) STModel ∞ (q∘T.symm) y ∧ q (T.symm y)=Q y ∧ ContDiffAt ℝ ∞ b y
  have ax:∀ᶠ v in 𝓝 x,a v:=(show Tendsto q (𝓝 x) (𝓝 p) from qx ▸ qc.tendsto x).eventually A.smooth_read
  have bt:∀ᶠ y in 𝓝 (T x),k y:=by
    rw [z]
    filter_upwards [eventually_eventually_nhds.mpr same,sm,bs] with y eqn rn bh
    exact ⟨rn.congr_of_eventuallyEq eqn,eqn.self_of_nhds,bh⟩
  obtain ⟨E,ex,ev,rev,src,tgt⟩:=shrinking_a_true_local_ordinary_projection_chart_at_its_original_center_makes_both_the_physical_source_germ_and_the_full_written_target_germ_hold_everywhere_in_the_same_open_chart T x xt a k ax bt
  refine ⟨E,ex,(ev x).trans z,?_,?_⟩
  · intro v h
    obtain ⟨sv,paid⟩:=src v h
    have vo:v∈O:=toS ▸ sv
    let w:O:=⟨v,vo⟩
    let y:=i.symm w
    have eqn:(i y).val=v:=congrArg Subtype.val (i.apply_symm_apply w)
    have hv:(A.read (q v)).2.1=T v:=by
      rw [←eqn]
      exact (angle y).trans (coord y).symm
    exact ⟨hv.trans (ev v).symm,paid⟩
  · intro y h
    obtain ⟨_,s,eq,breg⟩:=tgt y h
    refine ⟨?_,(congrArg q (rev y)).trans eq,breg⟩
    exact s.congr_of_eventuallyEq (Eventually.of_forall fun u=>congrArg q (rev u))
end
end EMClassification
#print axioms EMClassification.OriginalNormalizedSmoothNullLeafRoom.one_genuine_native_edge_graph_produces_an_open_chart_with_its_same_physical_inverse_section_map_smooth_at_every_target_and_its_actual_spacetime_reader_smooth_at_every_source
