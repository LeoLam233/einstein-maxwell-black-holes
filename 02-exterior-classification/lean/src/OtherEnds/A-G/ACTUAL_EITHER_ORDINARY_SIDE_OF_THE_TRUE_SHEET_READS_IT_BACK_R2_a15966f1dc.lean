import TOD6_OTHER_END_ACTUAL_EVERY_ORDINARY_POINT_OF_A_TRUE_LOCALLY_SMOOTH_SPACELIKE_FINITE_FACE_OWNS_A_SINGLE_NATIVE_SMOOTH_GENERATOR_ANGLE_GRAPH_AND_BOTH_PHYSICAL_INVERSE_READINGS_R2
import TOD6_ACTUAL_TIME_REVERSE_HORIZON_AND_RAY_REGION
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

theorem ClassificationInput.either_ordinary_sheet_of_the_actual_finite_face_smoothed_in_its_own_native_temporal_chart_has_an_actual_two_dimensional_smooth_graph_in_its_own_physical_generator_room
    (H:ClassificationInput (M:=M) (S:=S)) (p m:M) (upper:Bool) (ord:p∈(if upper then H.Hplus else H.Hminus))
    (ps:p∈(extChartAt STModel m).source) (F:OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel)(h:SpaceModel→ℝ):
    let e:=extChartAt STModel m;let K:Set M:={w|∃a:SpaceModel,(h a,a)∈F.source ∧ F (h a,a)=e w}
    p∈K→(∀ᶠ w in 𝓝 p,w∈K→let x:=e w;let q:=F.symm x
       ContDiffAt ℝ ∞ F.symm x ∧ ContDiffAt ℝ ∞ h q.2 ∧ ∃c>0,∀v:SpaceTimeModel,‖v‖=1→
        chartB (coordTensor H.g m) x v v≤0→chartB (coordTensor H.g m) x v (writtenTime H.timeDirection m x)≤0→
          let a:=fderiv ℝ F.symm x v;c≤a.1-fderiv ℝ h q.2 a.2)→
    let J:=if upper then H else H.horizonTimeReverse
    let face:=if upper then H.HplusClosed else H.HminusClosed
    ∃A:OriginalNormalizedSmoothNullLeafRoom J p,∃b:(ℝ×ℝ)→ℝ,
      let Q:=fun y:ℝ×ℝ=>A.toPhysical (b y,(y,0))
      b 0=0 ∧ Q 0=p ∧
        (∀ᶠ y in 𝓝 (0:ℝ×ℝ),ContDiffAt ℝ ∞ b y ∧ ContMDiffAt 𝓘(ℝ,ℝ×ℝ) STModel ∞ Q y ∧
          Q y∈K ∧ Q y∈face ∧ A.read (Q y)=(b y,(y,0))) ∧
        (∀ᶠ v in 𝓝 p,v∈K→v∈face→Q (A.read v).2.1=v):=by
  intro e K pk paid J face
  have gs:J.g=H.g:=by cases upper <;> rfl
  have cls:J.HplusClosed=face:=by cases upper <;> first | exact H.horizonTimeReverse_future_horizon | rfl
  have old:p∈J.Hplus:=by
    cases upper
    · exact ⟨H.horizonTimeReverse_future_horizon.symm ▸ ord.1,H.horizonTimeReverse_chronoFuture.symm ▸ ord.2⟩
    · exact ord
  have geometry:∀ᶠ w in 𝓝 p,w∈K→∃ρ:M→ℝ,ContMDiffAt STModel RModel ∞ ρ w ∧ ρ w=0 ∧ (∀ᶠ x in 𝓝 w,ρ x=0↔x∈K) ∧
      ∀v:TVec w,v≠0→mfderiv STModel RModel ρ w v=0→0<J.g w v v:=by
    filter_upwards [paid,(isOpen_extChartAt_source m).mem_nhds ps] with w slot ws
    intro wk
    obtain ⟨a,as,ae⟩:=wk
    have xt:e w∈F.target:=ae ▸ F.map_source as
    have eq:F.symm (e w)=(h a,a):=by rw [←ae,F.left_inv as]
    have value:(F.symm (e w)).1=h (F.symm (e w)).2:=by rw [eq]
    obtain ⟨fs,hs,c,cp,r⟩:=slot ⟨a,as,ae⟩
    obtain ⟨ρ,sc,zero,real,_,ker⟩:=H.actualS1_the_same_native_smooth_graph_at_its_real_finite_face_pays_a_true_ambient_defining_function_and_null_sign w m ws F h xt value fs hs c cp r
    refine ⟨ρ,sc,zero,real,?_⟩
    rw [gs];exact ker
  have out:=J.every_ordinary_point_of_an_actual_spacelike_finite_section_has_one_smooth_clock_over_the_same_two_physical_generator_labels_and_reconstructs_all_points_of_its_actual_closed_horizon_face p old K pk geometry
  rw [cls] at out
  exact out
end
end EMClassification
#print axioms EMClassification.ClassificationInput.either_ordinary_sheet_of_the_actual_finite_face_smoothed_in_its_own_native_temporal_chart_has_an_actual_two_dimensional_smooth_graph_in_its_own_physical_generator_room
