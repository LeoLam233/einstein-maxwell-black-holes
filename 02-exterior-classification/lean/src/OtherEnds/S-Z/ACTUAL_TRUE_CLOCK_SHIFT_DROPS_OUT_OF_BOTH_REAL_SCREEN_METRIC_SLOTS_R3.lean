import TOD6_OTHER_END_ACTUAL_GENUINE_COORDINATE_CHANGES_BETWEEN_TWO_REAL_CORNER_ANGLE_READERS_OF_THE_SAME_SEPARATED_DOUBLE_FACE_ARE_MUTUALLY_SMOOTH_AND_PRESERVE_THE_ACTUAL_SPACETIME_SCREEN_PAIRING_IN_BOTH_SLOTS_R3
import TOD6_OTHER_END_ACTUAL_ON_ANY_ALREADY_CHOSEN_ORIGINAL_ORDINARY_ANGLE_CHART_OVERLAPPING_THE_GENUINE_SMOOTH_CORNER_FLOW_A_UNIQUE_GERM_OF_TRANSVERSE_READINGS_IS_COMPUTED_WITH_THE_ACTUAL_NULL_CLOCK_HELD_FIXED_R3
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

theorem ClassificationInput.two_genuine_sheet_parametrizations_that_match_after_an_actual_smooth_clock_shift_have_the_same_physical_screen_metric_under_their_angular_transition_without_differentiating_any_lipschitz_old_edge
    {E V:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H:ClassificationInput (M:=M) (S:=S)) (A:E→M) (B:V×ℝ→M) (P:E→V) (s:E→ℝ) (x:E)
    (ps:DifferentiableAt ℝ P x) (ss:DifferentiableAt ℝ s x)
    (sm:MDifferentiableAt 𝓘(ℝ,V×ℝ) STModel B (P x,s x))
    (agree:A=ᶠ[𝓝 x] (fun y:E=>B (P y,s y)))
    (rad:let b:=(P x,s x);let J:=mfderiv 𝓘(ℝ,V×ℝ) STModel B b
      ∀w:V×ℝ,H.g (B b) (J (0,1)) (J w)=0):
    let b:=(P x,s x)
    let J:=mfderiv 𝓘(ℝ,V×ℝ) STModel B b
    ∀u v:E,H.g (A x) (mfderiv 𝓘(ℝ,E) STModel A x u) (mfderiv 𝓘(ℝ,E) STModel A x v)
      =H.g (B b) (J (fderiv ℝ P x u,0)) (J (fderiv ℝ P x v,0)):=by
  intro b J u v
  let C:=fun y:E=>(P y,s y)
  have c:HasFDerivAt C ((fderiv ℝ P x).prod (fderiv ℝ s x)) x:=ps.hasFDerivAt.prodMk ss.hasFDerivAt
  have md:MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,V×ℝ) C x:=mdifferentiableAt_iff_differentiableAt.mpr c.differentiableAt
  have same:A=ᶠ[𝓝 x] (B ∘ C):=agree
  have col(w:E):mfderiv 𝓘(ℝ,E) STModel A x w=J (fderiv ℝ P x w,fderiv ℝ s x w):=by
    rw [same.mfderiv_eq,mfderiv_comp x sm md,mfderiv_eq_fderiv,c.fderiv];rfl
  let g:=H.g (B b)
  let k:=J ((0:V),1)
  have expand(w:E):J (fderiv ℝ P x w,fderiv ℝ s x w)=J (fderiv ℝ P x w,0)+(fderiv ℝ s x w) • k:=by
    have split:(fderiv ℝ P x w,fderiv ℝ s x w)=(fderiv ℝ P x w,(0:ℝ))+(fderiv ℝ s x w) • ((0:V),(1:ℝ)):=by
      ext <;> simp
    let J₀:(V×ℝ)→L[ℝ]SpaceTimeModel:=J
    change J₀ (fderiv ℝ P x w,fderiv ℝ s x w)=J₀ (fderiv ℝ P x w,0)+(fderiv ℝ s x w) • J₀ (0,1)
    rw [split,map_add,map_smul]
  have zero(w:V×ℝ):g k (J w)=0:=rad w
  have rev(w:V×ℝ):g (J w) k=0:=(actualMetric_symmetry H.g H.lorentz (B b) (J w) k).trans (zero w)
  have tail:g k k=0:=zero (0,1)
  have p0:A x=B b:=agree.self_of_nhds
  rw [col u,col v,p0,expand u,expand v]
  change g _ _=g _ _
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,zero,rev,tail,mul_zero,add_zero]
end
end EMClassification
#print axioms EMClassification.ClassificationInput.two_genuine_sheet_parametrizations_that_match_after_an_actual_smooth_clock_shift_have_the_same_physical_screen_metric_under_their_angular_transition_without_differentiating_any_lipschitz_old_edge
