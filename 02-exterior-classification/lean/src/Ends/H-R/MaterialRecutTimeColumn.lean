import C30RSeatEndsStationaryMaterialGaussianRoom
import C30RSeatEndsEnteredPhysicalExponential
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- Writing the actual radial-time-angular exponential with the clock last
gives the SAME nonzero null time derivative as the original sheet, including
at the original finite edge. The inverse of the ambient spacetime chart is
used only on its true open target. -/
theorem writing_the_true_normal_exponential_with_the_physical_angular_and_radial_coordinates_first_keeps_the_original_sheet_time_derivative_exactly_on_the_zero_section
    {Y:Type*}[NormedAddCommGroup Y][NormedSpace ℝ Y]
    (H:ClassificationInput (M:=M) (S:=S))(b:ℝ×Y→M)(N:(z:ℝ×Y)→TVec (b z))(t:ℝ)(y:Y):
    let E:=ℝ×Y;let x:E:=(t,y);let p:=b x;let e:=extChartAt STModel p
    let j:=fun w:ℝ×E=>H.actualExpBase (b w.2,w.1 • N w.2)
    let z:E×ℝ:=((0,y),t);let K:=fun w:E×ℝ=>j (w.1.1,(w.2,w.1.2))
    ContMDiffAt 𝓘(ℝ,E) STModel ∞ b x→ContDiffAt ℝ ∞ (fun u:E=>chartForward p (b u) (N u)) x→
    (∀ᶠ w in 𝓝 ((0:ℝ),x),j w∈e.source)→
    K z=p ∧ ContMDiffAt 𝓘(ℝ,E×ℝ) STModel ∞ K z ∧
      mfderiv 𝓘(ℝ,E×ℝ) STModel K z ((0:E),1)=mfderiv 𝓘(ℝ,E) STModel b x ((1:ℝ),(0:Y)):=by
  intro E x p e j z K bs ns src
  have es:ContMDiffAt STModel STModel ∞ e p:=contMDiffAt_extChartAt' (mem_chart_source _ _)
  have fk:ContDiffAt ℝ ∞ (e∘b) x:=contMDiffAt_iff_contDiffAt.mp (es.comp x bs)
  obtain ⟨j0,sm,_⟩:=H.the_genuine_zero_radius_differential_of_the_physical_single_sheet_clock_collar_is_its_actual_sheet_differential_plus_the_same_normalized_outward_null_column b N x p (mem_extChartAt_source _) bs.continuousAt fk ns
  have rw0(w:E):j (0,w)=b w:=by
    let seed:M×SpaceTimeModel:=(b w,N w)
    obtain ⟨δ,dp,band⟩:=H.the_true_maximal_affine_parameter_interval_from_every_original_spacetime_event_and_tangent_contains_a_genuine_two_sided_initial_interval_from_the_actual_metric_equation_without_an_affine_completeness_hypothesis (b w) (N w)
    have r:=H.the_actual_canonical_physical_exponential_at_any_attained_signed_scalar_multiple_of_the_original_initial_velocity_is_the_same_true_maximal_affine_phase_with_its_velocity_scaled_by_that_very_scalar seed 0 (band ⟨neg_lt_zero.mpr dp,dp⟩)
    exact r.2.trans (congrArg Prod.fst (H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity seed).2.2.1)
  have jt:j (0,x)∈e.source:=src.self_of_nhds
  have inv:ContMDiffAt STModel STModel ∞ e.symm (e (j (0,x))):=
    (contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds (e.map_source jt))
  have jm:ContMDiffAt 𝓘(ℝ,ℝ×E) STModel ∞ j (0,x):=by
    have h:ContMDiffAt 𝓘(ℝ,ℝ×E) STModel ∞ (e∘j) (0,x):=contMDiffAt_iff_contDiffAt.mpr sm
    have comp:ContMDiffAt 𝓘(ℝ,ℝ×E) STModel ∞ (e.symm∘(e∘j)) (0,x):=ContMDiffAt.comp (f:=e∘j) (g:=(e.symm:SpaceTimeModel→M)) ((0:ℝ),x) inv h
    apply comp.congr_of_eventuallyEq
    filter_upwards [src] with a ha;exact (e.left_inv ha).symm
  let re:=fun w:(ℝ×Y)×ℝ=>(w.1.1,(w.2,w.1.2))
  have scm:ContDiff ℝ ∞ re:=by dsimp only [re];fun_prop
  have sr:ContMDiffAt 𝓘(ℝ,E×ℝ) 𝓘(ℝ,ℝ×E) ∞ re z:=contMDiffAt_iff_contDiffAt.mpr scm.contDiffAt
  have km:ContMDiffAt 𝓘(ℝ,E×ℝ) STModel ∞ K z:=ContMDiffAt.comp (f:=re) (g:=j) z jm sr
  let a:=fun s:ℝ=>(((0:ℝ),y),s)
  let d:=fun s:ℝ=>(s,y)
  have ad:HasDerivAt a ((0:E),1) t:=(hasDerivAt_const t ((0:ℝ),y)).prodMk (hasDerivAt_id' t)
  have dd:HasDerivAt d ((1:ℝ),(0:Y)) t:=(hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
  have am:MDifferentiableAt RModel 𝓘(ℝ,E×ℝ) a t:=mdifferentiableAt_iff_differentiableAt.mpr ad.differentiableAt
  have dm:MDifferentiableAt RModel 𝓘(ℝ,E) d t:=mdifferentiableAt_iff_differentiableAt.mpr dd.differentiableAt
  have da:mfderiv RModel 𝓘(ℝ,E×ℝ) a t (1:ℝ)=((0:E),1):=by rw [mfderiv_eq_fderiv];exact ad.deriv
  have de:mfderiv RModel 𝓘(ℝ,E) d t (1:ℝ)=((1:ℝ),(0:Y)):=by rw [mfderiv_eq_fderiv];exact dd.deriv
  have same:K∘a=b∘d:=funext (fun s=>rw0 (s,y))
  have left:=mfderiv_comp_apply t (km.mdifferentiableAt (by decide)) am (1:ℝ)
  have right:=mfderiv_comp_apply t (bs.mdifferentiableAt (by decide)) dm (1:ℝ)
  rw [da] at left
  rw [de] at right
  exact ⟨j0,km,left.symm.trans ((congrArg (fun f:ℝ→M=>mfderiv RModel STModel f t (1:ℝ)) same).trans right)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.writing_the_true_normal_exponential_with_the_physical_angular_and_radial_coordinates_first_keeps_the_original_sheet_time_derivative_exactly_on_the_zero_section
