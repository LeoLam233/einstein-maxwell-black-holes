import TOD2_FORWARD_KN_ACTUAL_A_TRUE_SPATIAL_CHANGE_OF_HORIZONTAL_BASIS_IN_THE_ORIGINAL_FOUR_DIMENSIONAL_CHART_HAS_ONLY_THE_RECHARTED_VERTICAL_BRACKET_WHEN_ITS_OWN_JACOBIAN_MIXED_ROWS_COMMUTE_M98
namespace EMClassification.Tod3.Recovery
open Tod4 SpinClifford Set Filter Matrix
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3700000
local notation "E" => SpaceTimeModel

theorem kn_actual_the_quadratic_original_spatial_normal_chart_has_an_honest_moving_horizontal_reparametrization_with_unit_projected_axes_and_exact_transformed_vertical_bracket_from_symmetry_of_its_true_hessian
    (π:E→L[ℝ]SpaceModel) (f g:SpaceModel→SpaceModel) (e:Ix3→E→E) (x T:E) (Q:SpinRealMatrix)
    (de:∀i,DifferentiableAt ℝ (e i) x) (axis:∀i,π (e i x)=endUnitAxis i)
    (br:∀i j,chartTrueFieldBracket (e i) (e j) x=Q i j • T)
    (atx:f (g (π x))=π x) (rev:(g∘f)=ᶠ[𝓝 (g (π x))] id) (dg:DifferentiableAt ℝ g (π x))
    (df:ContDiffAt ℝ 2 f (g (π x))):
    let σ:=g∘π
    let C:=fun a i:Ix3=>fun z:E=>actualSpatialJacobian f (σ z) a i
    let W:=knActualHorizontalBasisChange e C
    let J:=actualSpatialJacobian f (σ x)
    DifferentiableAt ℝ σ x ∧ (∀a i,DifferentiableAt ℝ (C a i) x) ∧
      (∀i,fderiv ℝ σ x (W i x)=endUnitAxis i) ∧
      ∀i j,chartTrueFieldBracket (W i) (W j) x=(J.transpose*Q*J) i j • T:=by
  intro σ C W J
  let y:=g (π x)
  have f₁:DifferentiableAt ℝ f y:=df.differentiableAt (by decide)
  have gr:DifferentiableAt ℝ g (f y):=atx.symm ▸ dg
  have ds:HasFDerivAt σ ((fderiv ℝ g (π x)).comp π) x:=dg.hasFDerivAt.comp x π.hasFDerivAt
  have inv:(fderiv ℝ g (π x)).comp (fderiv ℝ f y)=ContinuousLinearMap.id ℝ SpaceModel:=by
    have H:=gr.hasFDerivAt.comp y f₁.hasFDerivAt
    have invEq:=H.congr_of_eventuallyEq rev.symm
    have eq:=invEq.unique (hasFDerivAt_id y)
    rwa [atx] at eq
  have slot(a i:Ix3):DifferentiableAt ℝ (fun z=>actualSpatialJacobian f z a i) y:=
    (actual_spatial_jacobian_slot_jet f y df a i).differentiableAt
  have cs(a i:Ix3):DifferentiableAt ℝ (C a i) x:=by
    change DifferentiableAt ℝ ((fun z=>actualSpatialJacobian f z a i)∘σ) x
    have hs:DifferentiableAt ℝ (fun z=>actualSpatialJacobian f z a i) (σ x):=slot a i
    exact hs.comp x ds.differentiableAt
  have piW(i:Ix3):π (W i x)=fderiv ℝ f y (endUnitAxis i):=by
    change π (∑a:Ix3,J a i • e a x)=_
    rw [map_sum];simp only [map_smul,axis]
    change (∑a:Ix3,actualSpatialTransferMatrix (fderiv ℝ f y) a i • endUnitAxis a)=_
    simp only [actual_spatial_transfer_axis,sum_smul_endUnitAxis]
  have ax(i:Ix3):fderiv ℝ σ x (W i x)=endUnitAxis i:=by
    rw [ds.fderiv,ContinuousLinearMap.comp_apply,piW]
    exact congrArg (fun L:SpaceModel→L[ℝ]SpaceModel=>L (endUnitAxis i)) inv
  have jet(a i j:Ix3):fderiv ℝ (C a i) x (W j x)=normCutSpatialPartial (fun z=>actualSpatialJacobian f z a i) y j:=by
    have d:HasFDerivAt (C a i) ((fderiv ℝ (fun z=>actualSpatialJacobian f z a i) y).comp (fderiv ℝ σ x)) x:=by
      change HasFDerivAt ((fun z=>actualSpatialJacobian f z a i)∘σ) ((fderiv ℝ (fun z=>actualSpatialJacobian f z a i) (σ x)).comp (fderiv ℝ σ x)) x
      have hs:DifferentiableAt ℝ (fun z=>actualSpatialJacobian f z a i) (σ x):=slot a i
      exact hs.hasFDerivAt.comp x ds.differentiableAt.hasFDerivAt
    rw [d.fderiv,ContinuousLinearMap.comp_apply,ax];rfl
  refine ⟨ds.differentiableAt,cs,ax,?_⟩
  intro i j
  exact kn_actual_true_commuting_changes_of_spatial_horizontal_coordinates_transform_the_original_vertical_curvature_by_both_jacobian_slots_and_generate_no_new_tangent_bracket e C Q x T de cs br
    (fun k l b=>(jet b l k).trans ((actual_spatial_jacobian_mixed_jet f y df k l b).trans (jet b k l).symm)) i j

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_quadratic_original_spatial_normal_chart_has_an_honest_moving_horizontal_reparametrization_with_unit_projected_axes_and_exact_transformed_vertical_bracket_from_symmetry_of_its_true_hessian
