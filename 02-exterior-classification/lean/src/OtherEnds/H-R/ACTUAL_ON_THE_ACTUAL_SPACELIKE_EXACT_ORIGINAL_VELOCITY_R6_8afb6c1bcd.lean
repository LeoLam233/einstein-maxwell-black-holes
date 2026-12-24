import TOD6_OTHER_END_ACTUAL_EVERY_ACTUAL_VECTOR_IN_THE_KERNEL_OF_A_SMOOTH_REGULAR_FINITE_SECTION_DEFINING_EQUATION_IS_REALIZED_BY_A_SMOOTH_CURVE_OF_THAT_VERY_LEVEL_WITH_THE_EXACT_REQUESTED_VELOCITY_R5
import CHRONOLOGY_PHYSICAL_CHART_BRIDGE_R4
import TOD4_TOD5_S1_ACTUAL_THE_TRUE_SMOOTHED_FINITE_FACE_OWNS_ITS_AMBIENT_DEFINING_FUNCTION_AND_POSITIVE_NULL_DIFFERENTIAL_R2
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

theorem a_true_ambient_finite_section_with_regular_defining_function_realizes_each_physical_vector_in_its_kernel_by_an_original_smooth_arc_of_the_very_same_section
    (p:M) (K:Set M) (ρ:M→ℝ) (W k:TVec p) (Sρ:ContMDiffAt STModel RModel ∞ ρ p)
    (zρ:ρ p=0) (cut:∀ᶠ x in 𝓝 p,ρ x=0↔x∈K) (n:mfderiv STModel RModel ρ p W=0) (a:mfderiv STModel RModel ρ p k≠0):
    ∃u:ℝ→M,u 0=p ∧ ContMDiffAt RModel STModel ∞ u 0 ∧ HEq (velocity u 0) W ∧ ∀ᶠ t in 𝓝 (0:ℝ),u t∈K:=by
  let e:=extChartAt STModel p
  let z:=e p
  let D:=chartForward p p
  let f:=ρ ∘ e.symm
  have ep:p∈e.source:=mem_extChartAt_source p
  have ez:z∈e.target:=e.map_source ep
  have inv:e.symm z=p:=e.left_inv ep
  have es:ContMDiffAt STModel STModel ∞ e p:=contMDiffAt_extChartAt' (I:=STModel) (x:=p) (by simpa only [e,extChartAt_source] using ep)
  have er:ContMDiffAt STModel STModel ∞ e.symm z:=(contMDiffOn_extChartAt_symm (I:=STModel) (n:=∞) p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds ez)
  have rs:ContMDiffAt STModel RModel ∞ ρ (e.symm z):=inv.symm ▸ Sρ
  have fs:ContDiffAt ℝ ∞ f z:=contMDiffAt_iff_contDiffAt.mp (rs.comp z er)
  have zero:f z=0:=(congrArg ρ inv).trans zρ
  have read:(f ∘ e)=ᶠ[𝓝 p]ρ:=(show ∀ᶠ y:M in 𝓝 p,y∈e.source from (isOpen_extChartAt_source p).mem_nhds ep).mono (fun x hx=>congrArg ρ (e.left_inv hx))
  have jet(w:TVec p):fderiv ℝ f z (D w)=mfderiv STModel RModel ρ p w:=by
    have sm:ContMDiffAt STModel RModel ∞ f (e p):=contMDiffAt_iff_contDiffAt.mpr fs
    have h:mfderiv STModel RModel (f ∘ e) p=mfderiv STModel RModel ρ p:=read.mfderiv_eq
    rw [mfderiv_comp p (sm.mdifferentiableAt (by simp)) (es.mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at h
    exact DFunLike.congr_fun h w
  obtain ⟨v,v0,vs,vd,kept⟩:=on_a_true_smooth_regular_level_every_vector_in_its_differential_kernel_is_realized_by_an_actual_curve_of_the_same_level_with_that_exact_velocity f z (D W) (D k) fs zero ((jet W).trans n) (by rw [jet];exact a)
  let u:=e.symm ∘ v
  have u0:u 0=p:=(congrArg e.symm v0).trans inv
  have ex:ContMDiffAt STModel STModel ∞ e.symm (v 0):=v0.symm ▸ er
  have us:ContMDiffAt RModel STModel ∞ u 0:=ex.comp 0 (contMDiffAt_iff_contDiffAt.mpr vs)
  have vt:Tendsto v (𝓝 0) (𝓝 z):=by simpa only [v0] using vs.continuousAt.tendsto
  have ut:Tendsto u (𝓝 0) (𝓝 p):=by simpa only [u0] using us.continuousAt.tendsto
  have ro:(e ∘ u)=ᶠ[𝓝 0]v:=(vt.eventually ((isOpen_extChartAt_target p).mem_nhds ez)).mono (fun t h=>e.right_inv h)
  have c:(chartForward p (u 0) (velocity u 0))=D W:=
    (chronologyActualForwardChartJet u p 0 (us.mdifferentiableAt (by simp)) (u0.symm ▸ ep)).1.unique (vd.congr_of_eventuallyEq ro)
  have compare {x y:M}(X:TVec x)(Y:TVec y)(eq:x=y)(xs:x∈e.source)(same:chartForward p x X=chartForward p y Y):HEq X Y:=by
    subst y
    apply heq_of_eq
    have q:=congrArg (chartBackward p x) same
    simpa only [chartBackward_forward p x xs] using q
  refine ⟨u,u0,us,compare (velocity u 0) W u0 (u0.symm ▸ ep) c,?_⟩
  filter_upwards [kept,ut.eventually cut] with t h k₀
  exact k₀.mp h
end
end EMClassification
#print axioms EMClassification.a_true_ambient_finite_section_with_regular_defining_function_realizes_each_physical_vector_in_its_kernel_by_an_original_smooth_arc_of_the_very_same_section
