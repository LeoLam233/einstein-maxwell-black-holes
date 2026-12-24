import TOD6_OTHER_END_ACTUAL_EACH_SELECTED_ACTUAL_BIFURCATING_EDGE_HAS_AN_ANGULAR_KILLING_FLOW_THAT_PRESERVES_ITS_OWN_SMOOTH_METRIC_IN_BOTH_SLOTS_ON_A_FULL_TRUE_GERM_OF_LABELS_AND_STATIONARY_TIMES_R4
import TOD6_OTHER_END_ACTUAL_AT_ONE_SELECTED_ORIGINAL_SEPARATED_LABEL_ANY_TWO_REAL_OPEN_SIDE_REPRESENTATIVES_HAVE_IDENTICAL_CLOSURES_ON_A_SINGLE_UNRESTRICTED_SPACETIME_NEIGHBORHOOD_R2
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

theorem ClassificationInput.two_real_corner_surface_immersions_of_one_fixed_physical_closed_double_face_have_smooth_inverse_angular_changes_preserving_the_original_spacetime_metric_on_the_full_germ
    {E V:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H:ClassificationInput (M:=M) (S:=S)) (K:Set M) (p:M) (J:E→M) (B:V→M) (a:M→E) (b:M→V) (j:E) (k:V)
    (j0:J j=p) (b0:B k=p) (a0:a p=j) (r0:b p=k)
    (jr:∀ᶠ x in 𝓝 j,ContMDiffAt 𝓘(ℝ,E) STModel ∞ J x ∧ J x∈K ∧ a (J x)=x)
    (br:∀ᶠ x in 𝓝 k,ContMDiffAt 𝓘(ℝ,V) STModel ∞ B x ∧ B x∈K ∧ b (B x)=x)
    (read:∀ᶠ x in 𝓝 p,ContMDiffAt STModel 𝓘(ℝ,E) ∞ a x ∧ ContMDiffAt STModel 𝓘(ℝ,V) ∞ b x ∧
       (x∈K→J (a x)=x ∧ B (b x)=x)):
    let P:=b ∘ J
    let Q:=a ∘ B
    P j=k ∧ Q k=j ∧
      (∀ᶠ x in 𝓝 j,ContDiffAt ℝ ∞ P x ∧ B (P x)=J x ∧ Q (P x)=x ∧ ∀u v:E,
       H.g (B (P x)) (mfderiv 𝓘(ℝ,V) STModel B (P x) (fderiv ℝ P x u)) (mfderiv 𝓘(ℝ,V) STModel B (P x) (fderiv ℝ P x v))=
       H.g (J x) (mfderiv 𝓘(ℝ,E) STModel J x u) (mfderiv 𝓘(ℝ,E) STModel J x v)) ∧
      ∀ᶠ z in 𝓝 k,ContDiffAt ℝ ∞ Q z ∧ J (Q z)=B z ∧ P (Q z)=z:=by
  intro P Q
  have pj:P j=k:=(congrArg b j0).trans r0
  have qk:Q k=j:=(congrArg a b0).trans a0
  have jt:Tendsto J (𝓝 j) (𝓝 p):=by simpa only [j0] using jr.self_of_nhds.1.continuousAt.tendsto
  have bt:Tendsto B (𝓝 k) (𝓝 p):=by simpa only [b0] using br.self_of_nhds.1.continuousAt.tendsto
  have first:∀ᶠ x in 𝓝 j,ContDiffAt ℝ ∞ P x ∧ B (P x)=J x ∧ Q (P x)=x:=by
    filter_upwards [jr,jt.eventually read] with x jx ax
    have eq:B (P x)=J x:=(ax.2.2 jx.2.1).2
    exact ⟨contMDiffAt_iff_contDiffAt.mp (ax.2.1.comp x jx.1),eq,(congrArg a eq).trans jx.2.2⟩
  have pt:Tendsto P (𝓝 j) (𝓝 k):=by simpa only [pj] using first.self_of_nhds.1.continuousAt.tendsto
  refine ⟨pj,qk,?_,?_⟩
  · have germ:=eventually_eventually_nhds.mpr (first.mono (fun _ f=>f.2.1))
    filter_upwards [first,germ,pt.eventually br] with x fx near bx
    refine ⟨fx.1,fx.2.1,fx.2.2,?_⟩
    intro u v
    have sm:MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,V) P x:=mdifferentiableAt_iff_differentiableAt.mpr (fx.1.differentiableAt (by simp))
    have maps:(B ∘ P)=ᶠ[𝓝 x] J:=near
    have col(w:E):mfderiv 𝓘(ℝ,E) STModel J x w=mfderiv 𝓘(ℝ,V) STModel B (P x) (fderiv ℝ P x w):=by
      have identity:=congrArg (fun A:TangentSpace 𝓘(ℝ,E) x→L[ℝ]TangentSpace STModel ((B ∘ P) x)=>A w) (maps.mfderiv_eq (I:=𝓘(ℝ,E)) (I':=STModel))
      change mfderiv 𝓘(ℝ,E) STModel (B ∘ P) x w=mfderiv 𝓘(ℝ,E) STModel J x w at identity
      rw [←identity,mfderiv_comp x (bx.1.mdifferentiableAt (by simp)) sm,mfderiv_eq_fderiv]
      rfl
    rw [←col u,←col v,fx.2.1]
  · filter_upwards [br,bt.eventually read] with x bx ax
    have eq:J (Q x)=B x:=(ax.2.2 bx.2.1).1
    exact ⟨contMDiffAt_iff_contDiffAt.mp (ax.1.comp x bx.1),eq,(congrArg b eq).trans bx.2.2⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.two_real_corner_surface_immersions_of_one_fixed_physical_closed_double_face_have_smooth_inverse_angular_changes_preserving_the_original_spacetime_metric_on_the_full_germ
