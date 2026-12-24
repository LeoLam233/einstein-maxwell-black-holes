import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_MOVING_EXPONENTIAL_HAS_THE_TRUE_WRITTEN_GERM_ZERO_LAUNCH_JET_AND_TWO_DERIVATIVES_AT_EACH_ADMITTED_PHASE
import TOD6_HORIZON_GENERATOR_CANONICAL_PHYSICAL_TUBE_DEFINITION_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- True original spatial derivative of the exponential of any linear
physical screen combination, before restricting to the two marked axes. -/
theorem ClassificationInput.other_end_actual_linear_original_screen_exponential_at_zero_has_its_full_untwisted_physical_mfderivative
    (H:ClassificationInput (M:=M) (S:=S)) {Q:Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (p:M) (B:Q→L[ℝ]SpaceTimeModel) :
    let F:=fun z:Q => H.actualExpBase (p,B z)
    F 0=p ∧ MDifferentiableAt 𝓘(ℝ,Q) STModel F 0 ∧ ∀ z:Q,mfderiv 𝓘(ℝ,Q) STModel F 0 z=B z := by
  dsimp only
  let x : Q := 0
  let e := extChartAt STModel p
  let o := e p
  let b := fun _:Q => p
  let w : Q→SpaceTimeModel := B
  let F := fun z:Q => H.actualExpBase (p,w z)
  let m := chartForward p p
  let L : Q→L[ℝ]SpaceTimeModel := m.comp B
  have hsrc : p∈e.source := mem_extChartAt_source p
  have h0 : w x=0 := B.map_zero
  have hF0 : F x=p := by change H.actualExpBase (p,w x)=p; rw [h0]; exact congrArg Prod.fst (H.actualExpPhase_zero_launch p)
  have hW : (fun z:Q => chartForward p (b z) (w z))=L := rfl
  have hBase : HasFDerivAt (fun z:Q => e (b z)) (0:Q→L[ℝ]SpaceTimeModel) x := by
    change HasFDerivAt (fun _:Q => e p) (0:Q→L[ℝ]SpaceTimeModel) x
    exact hasFDerivAt_const (c:=e p) (x:=x)
  have hD : HasFDerivAt (e ∘ F) L x := by
    have hV : HasFDerivAt (fun z:Q => chartForward p (b z) (w z)) L x := hW.symm ▸ L.hasFDerivAt
    have h := H.other_end_actual_original_moving_zero_launch_differential_is_the_true_base_plus_direction b w x p hsrc
      continuousAt_const h0 0 L hBase hV
    rw [zero_add] at h
    exact h
  obtain ⟨A⟩ := actualChartIVP_exists H.g H.g_smooth H.lorentz p e.target
    (isOpen_extChartAt_target p) (Subset.refl _) o (e.map_source hsrc)
  have hA : phaseIn p (p,w x)∈A.domain := by
    change (o,m (w x))∈A.domain
    have hm₀ : m (w x)=0 := (congrArg m h0).trans m.map_zero
    rw [hm₀]
    exact A.domain_mem
  have hC : ContinuousAt (fun z:Q => chartForward p (b z) (w z)) x := hW.symm ▸ L.continuous.continuousAt
  have hs : ∀ᶠ z in 𝓝 x, F z∈e.source :=
    (H.other_end_actual_native_exp_has_one_exact_written_germ_over_any_moving_admitted_physical_phase
      b w x p hsrc continuousAt_const hC A hA).mono (fun _ h => h.1)
  have hFx : F x∈e.source := hs.self_of_nhds
  have hInv : ContMDiffAt STModel STModel 1 e.symm (e (F x)) :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds (e.map_source hFx))
  have hf : MDifferentiableAt 𝓘(ℝ,Q) STModel F x := by
    have hEF : MDifferentiableAt 𝓘(ℝ,Q) STModel (e ∘ F) x := mdifferentiableAt_iff_differentiableAt.mpr hD.differentiableAt
    apply ((hInv.mdifferentiableAt (by decide)).comp x hEF).congr_of_eventuallyEq
    exact hs.mono (fun y hy => (e.left_inv hy).symm)
  refine ⟨hF0,hf,?_⟩
  intro z
  have he : MDifferentiableAt STModel STModel e (F x) := mdifferentiableAt_extChartAt
    (I:=STModel) (x:=p) (by simpa only [e,extChartAt_source] using hFx)
  have hRead : fderiv ℝ (e ∘ F) x z=chartForward p (F x) (mfderiv 𝓘(ℝ,Q) STModel F x z) := by
    rw [←mfderiv_eq_fderiv,mfderiv_comp x he hf]; rfl
  rw [hD.fderiv] at hRead
  have hRight : L z=chartForward p (F x) (w z) := by
    rw [hF0]; exact (congrFun hW z).symm
  exact ((chartBackward_forward p (F x) hFx _).symm.trans
    (congrArg (chartBackward p (F x)) (hRead.symm.trans hRight))).trans (chartBackward_forward p (F x) hFx _)

theorem ClassificationInput.other_end_actual_native_first_disk_spatial_mfderivative_at_zero_recovers_the_exact_two_original_vectors
    (H:ClassificationInput (M:=M) (S:=S)) (p:M) (u v:TVec p) :
    let F := fun z:ℝ×ℝ => H.actualExpBase (p,z.1 • u+z.2 • v)
    F 0=p ∧ MDifferentiableAt 𝓘(ℝ,ℝ×ℝ) STModel F 0 ∧ ∀ z:ℝ×ℝ,
      mfderiv 𝓘(ℝ,ℝ×ℝ) STModel F 0 z=z.1 • u+z.2 • v := by
  let B : (ℝ×ℝ)→L[ℝ]SpaceTimeModel := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u+
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v
  exact H.other_end_actual_linear_original_screen_exponential_at_zero_has_its_full_untwisted_physical_mfderivative p B

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_native_first_disk_spatial_mfderivative_at_zero_recovers_the_exact_two_original_vectors
#print axioms EMClassification.ClassificationInput.other_end_actual_linear_original_screen_exponential_at_zero_has_its_full_untwisted_physical_mfderivative
