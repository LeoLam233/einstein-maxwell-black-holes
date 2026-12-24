import C30RSeatEndsNativeSmoothInverseAtReference
import C30RSeatEndsUniformReferenceInverses
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- On the whole compact physical angular screen, a single signed r-width
is sufficient for the local smooth inverses of the actual four-dimensional
Gaussian material exponential at reference time. The angle manifold and
the transverse null are retained, rather than a chart or radius for each
fiber used as a further hypothesis. -/
theorem the_actual_compact_ordinary_angular_screen_and_its_inward_normal_give_one_uniform_signed_width_with_genuine_smooth_material_chart_inverses_near_every_zero_time_reference_point
    {C:Type*}[TopologicalSpace C][CompactSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
    (H:ClassificationInput (M:=M) (S:=S))(V:ℝ×C→M)(γ:C→(ℝ×ℝ)→L[ℝ](ℝ×ℝ)→L[ℝ]ℝ)
    (N:(w:ℝ×C)→TVec (V w)):
    let I:=𝓘(ℝ,ℝ×ℝ);let K:=RModel.prod I;let I4:=RModel.prod K
    let D:=fun w=>mfderiv K STModel V w;let E:=ℝ×(ℝ×ℝ);let J:=fun w:ℝ×(ℝ×C)=>H.actualExpBase (V w.2,w.1 • N w.2)
    ContMDiff K STModel ∞ V→(∀w,Injective (D w))→
    (∀w,∀a b:E,H.g (V w) (D w a) (D w b)=γ w.2 a.2 b.2)→
    (∀u v,v≠0→0<γ u v v)→(∀w,H.g (V w) (D w (1,0)) (H.timeDirection (V w))<0)→
    (∀w,H.g (V w) (D w (1,0)) (N w)=1 ∧ (∀a:ℝ×ℝ,H.g (V w) (D w (0,a)) (N w)=0) ∧ H.g (V w) (N w) (N w)=0)→
      ∃δ>0,∀s∈Ioo (-δ) δ,∀y:C,∃B:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,
        (s,0,y)∈B.source ∧ EqOn J B B.source ∧
        ∀z∈B.source,ContMDiffAt I4 STModel ∞ J z ∧ ContMDiffAt STModel I4 ∞ B.symm (J z):=by
  classical
  intro I K I4 D E J vs rank metric pos dir normal
  let T:Set (ℝ×(ℝ×C)):={x|∃B:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,x∈B.source ∧ EqOn J B B.source ∧
    ∀z∈B.source,ContMDiffAt I4 STModel ∞ J z ∧ ContMDiffAt STModel I4 ∞ B.symm (J z)}
  have op:IsOpen T:=isOpen_iff_mem_nhds.mpr (by
    rintro x ⟨B,xb,eq,sm⟩
    exact mem_of_superset (B.open_source.mem_nhds xb) (fun z h=>⟨B,h,eq,sm⟩))
  have base(y:C):((0:ℝ),((0:ℝ),y))∈T:=by
    let c:=chartAt (ℝ×ℝ) y;let x:E:=(0,c y);let Z:=fun z:E=>(z.1,c.symm z.2);let p:=V (Z x)
    obtain ⟨G,O,oo,at0,all,changeF,field⟩:=each_native_material_angle_and_physical_time_level_has_one_true_two_sided_smooth_open_signed_exponential_chart_with_its_exact_radial_metric_row_on_every_point H V γ N 0 y vs rank metric pos dir normal
    apply native_ordinary_four_dimensional_smooth_written_room_gives_the_same_actual_material_immersion_with_a_smooth_two_sided_inverse_on_an_open_spacetime_neighbourhood J (0,(0,y)) p
    refine ⟨G,O,oo,at0,all,changeF,fun z h=>⟨?_,(field z h).2.2.1,(field z h).2.2.2.1⟩⟩
    change H.actualExpBase (V (Z z.2),z.1 • N (Z z.2)) ∈ (chartAt SpaceTimeModel p).source
    have keep:H.actualExpBase (V (Z z.2),z.1 • N (Z z.2))∈(extChartAt STModel p).source:=(field z h).1
    rwa [extChartAt_source] at keep
  let read:=fun z:ℝ×C=>(z.1,((0:ℝ),z.2))
  have rc:Continuous read:=continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have all:({(0:ℝ)}:Set ℝ)×ˢ (univ:Set C)⊆read ⁻¹' T:=by
    rintro ⟨t,y⟩ ⟨ht,_⟩;obtain rfl:t=0:=ht;exact base y
  obtain ⟨U,G,uo,_,at0,full,inside⟩:=generalized_tube_lemma isCompact_singleton isCompact_univ (op.preimage rc) all
  obtain ⟨δ,dp,run⟩:=Metric.mem_nhds_iff.mp (uo.mem_nhds (at0 (mem_singleton _)))
  refine ⟨δ,dp,?_⟩
  intro s hs y
  exact inside (show (s,y)∈U×ˢG from ⟨run (by rw [mem_ball_zero_iff,Real.norm_eq_abs];exact abs_lt.mpr hs),full (mem_univ y)⟩)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_compact_ordinary_angular_screen_and_its_inward_normal_give_one_uniform_signed_width_with_genuine_smooth_material_chart_inverses_near_every_zero_time_reference_point
