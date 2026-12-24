import C30RSeatEndsTheExteriorDerivativeOfTheActualStationaryCovectorInAnyTruePositivePartOfASignedOrVirtualEndChartIsExactlyTheOriginalKomarFormOnAllFourNativeColumnsR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Tod3.Recovery Tod4
open scoped Topology ContDiff Matrix Manifold
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Differentiate the genuine action at an actual event, even when it has only
been expressed as a germ in the material chart. No putative value of the original
Killing vector at an added corner is used. -/
theorem the_actual_differential_of_a_positive_material_writer_sends_the_exact_physical_stationary_motion_to_the_old_spacetime_generator
    (H:ClassificationInput (M:=M) (S:=S))(X:E→M)(x:E)(xs:MDifferentiableAt STModel STModel X x)
    (a:ℝ→E)(v:E)(zero:a 0=x)(der:HasDerivAt a v 0)
    (motion:(X∘a)=ᶠ[𝓝 (0:ℝ)] fun t=>H.flow.eval t (X x)):
    mfderiv STModel STModel X x v=H.T (X x):=by
  let c:=fun t:ℝ=>H.flow.eval t (X x)
  have xa:MDifferentiableAt STModel STModel X (a 0):=zero.symm ▸ xs
  have md:MDifferentiableAt RModel STModel a 0:=der.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have mid:=mfderiv_comp_apply (I:=RModel) (I':=STModel) (I'':=STModel) (g:=X) (f:=a) 0 xa md (1:ℝ)
  have first:mfderiv RModel STModel a 0 (1:ℝ)=v:=by
    rw [mfderiv_eq_fderiv,der.hasFDerivAt.fderiv];change (1:ℝ) • v=v;exact one_smul ℝ v
  have sourceEq:HEq (mfderiv STModel STModel X (a 0) (mfderiv RModel STModel a 0 (1:ℝ)))
      (mfderiv STModel STModel X x v):=by rw [first,zero]
  have target:HEq (velocity c 0) (H.T (X x)):=by
    change HEq (velocity (fun t=>H.flow.eval t (X x)) 0) (H.T (X x))
    rw [(H.complete_generator (X x)).2 0,H.flow.zero]
  have eq:=motion.mfderiv_eq (I:=RModel) (I':=STModel)
  have vel:HEq (velocity (X∘a) 0) (velocity c 0):=by
    exact heq_of_eq (DFunLike.congr_fun eq (1:ℝ))
  exact eq_of_heq (sourceEq.symm.trans ((heq_of_eq mid).symm.trans (vel.trans target)))

def genuineMaterialActionGenerator (A:ℝ×E→E)(x:E):E:=fderiv ℝ A (0,x) (1,0)

/-- The material field exists on the whole *signed* room from the smooth
action there. Only the equality with the spacetime action is restricted to
the positive quadrant. T therefore supplies a genuine two-sided smooth
coordinate row even at a virtual origin. -/
theorem the_true_stationary_action_of_a_material_end_pays_the_entire_smooth_written_generator_without_postulating_a_signed_continuation_of_the_physical_vector
    (H:ClassificationInput (M:=M) (S:=S))(X:E→M)(A:ℝ×E→E)(Sg U:Set E)
    (sm:∀x∈Sg,ContDiffAt ℝ ∞ A (0,x))(sub:U⊆Sg)(js:∀x∈U,ContMDiffAt STModel STModel ∞ X x)
    (zero:∀x∈U,A (0,x)=x)(action:∀x∈U,∀ᶠ t:ℝ in 𝓝 0,X (A (t,x))=H.flow.eval t (X x)):
    ContDiffOn ℝ ∞ (genuineMaterialActionGenerator A) Sg ∧
      ∀x∈U,mfderiv STModel STModel X x (genuineMaterialActionGenerator A x)=H.T (X x):=by
  constructor
  · intro x hx
    exact ((((sm x hx).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).comp x
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  · intro x hx
    have at0:HasDerivAt (fun t:ℝ=>(t,x)) (1,0) 0:=(hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have da:HasDerivAt (fun t:ℝ=>A (t,x)) (genuineMaterialActionGenerator A x) 0:=
      ((sm x (sub hx)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 at0
    exact the_actual_differential_of_a_positive_material_writer_sends_the_exact_physical_stationary_motion_to_the_old_spacetime_generator
      H X x ((js x hx).mdifferentiableAt (by simp)) _ _ (zero x hx) da (action x hx)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_differential_of_a_positive_material_writer_sends_the_exact_physical_stationary_motion_to_the_old_spacetime_generator
#print axioms EMClassification.C30RSeatEnds.the_true_stationary_action_of_a_material_end_pays_the_entire_smooth_written_generator_without_postulating_a_signed_continuation_of_the_physical_vector
