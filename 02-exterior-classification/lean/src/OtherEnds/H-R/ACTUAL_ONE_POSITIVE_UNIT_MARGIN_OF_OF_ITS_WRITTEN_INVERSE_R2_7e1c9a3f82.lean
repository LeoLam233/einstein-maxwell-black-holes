import TOD6_HORIZON_GENERATOR_ACTUAL_TUBE_WRITTEN_INVERSE_ATLAS_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_INVERSE_NORM_FROM_UNIT_MARGIN
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]

/-- The inverse differential in the very same written chart, not just the
inverse of a formal matrix. The local map into spacetime is valid without
any global injectivity, and all nearby inverse values on this branch
are values of the actual inverse function. -/
theorem horizon_actual_lower_bound_on_the_real_full_jacobian_produces_an_original_local_branch_with_the_written_inverse_derivative_bound
    (F:E→M) (x:E) (p:M) (a:ℝ) (ha:0<a)
    (hdim:Module.finrank ℝ E=Module.finrank ℝ SpaceTimeModel)
    (hSrc:∀ᶠ z in 𝓝 x,F z∈(extChartAt STModel p).source)
    (hD:ContDiffAt ℝ (1+1) (extChartAt STModel p ∘ F) x)
    (hLow:∀ v:E,‖v‖=1 → a≤‖fderiv ℝ (extChartAt STModel p ∘ F) x v‖) :
    let G:=extChartAt STModel p ∘ F
    (∃ e:OpenPartialHomeomorph E M,x∈e.source ∧ EqOn e F e.source) ∧
      ∃ e:OpenPartialHomeomorph E SpaceTimeModel,(∀ z:E,e z=G z) ∧ x∈e.source ∧ G x∈e.target ∧
        ContDiffAt ℝ (1+1) e.symm (G x) ∧ ‖fderiv ℝ e.symm (G x)‖≤a⁻¹ := by
  let G:=extChartAt STModel p ∘ F
  let A:=fderiv ℝ G x
  have hI:Injective A:=by
    apply (injective_iff_map_eq_zero A.toLinearMap).mpr
    intro v h
    by_contra hv
    have hp:0<‖v‖:=norm_pos_iff.mpr hv
    let w:=‖v‖⁻¹ • v
    have hw:‖w‖=1:=by
      simp only [w,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
      exact inv_mul_cancel₀ hp.ne'
    have hW:a≤‖A w‖:=hLow w hw
    have hz:A v=0:=h
    simp only [w,map_smul,hz,smul_zero,norm_zero] at hW
    exact (not_le_of_gt ha) hW
  have hOnto:Surjective A:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=A.toLinearMap) hdim).mp hI
  let L: E≃L[ℝ]SpaceTimeModel:=(LinearEquiv.ofBijective A.toLinearMap ⟨hI,hOnto⟩).toContinuousLinearEquiv
  have hA:HasFDerivAt G L.toContinuousLinearMap x:=(hD.differentiableAt (by decide)).hasFDerivAt
  let e:=hD.toOpenPartialHomeomorph G hA (by decide)
  have hx:x∈e.source:=hD.mem_toOpenPartialHomeomorph_source hA (by decide)
  have hz:G x∈e.target:=hD.image_mem_toOpenPartialHomeomorph_target hA (by decide)
  have hs:ContDiffAt ℝ (1+1) e.symm (G x):=hD.to_localInverse hA (by decide)
  let D:=fderiv ℝ e.symm (G x)
  have he:HasFDerivAt e.symm D (G x):=(hs.differentiableAt (by decide)).hasFDerivAt
  have hId:HasFDerivAt (fun v:E => v) (D.comp L.toContinuousLinearMap) x:=by
    apply (he.comp x hA).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact (e.left_inv hy).symm
  have hi:D.comp L.toContinuousLinearMap=ContinuousLinearMap.id ℝ E:=hId.unique (hasFDerivAt_id x)
  have hInv:D=L.symm.toContinuousLinearMap:=by
    apply ContinuousLinearMap.ext
    intro v
    have hEval:=DFunLike.congr_fun hi (L.symm v)
    change D (L (L.symm v))=L.symm v at hEval
    rwa [L.apply_symm_apply] at hEval
  refine ⟨horizon_generator_actual_tube_local_inverse_from_written F x p hdim hSrc hD hI,e,fun _ => rfl,hx,hz,hs,?_⟩
  change ‖D‖≤a⁻¹
  rw [hInv]
  exact horizon_actual_local_inverse_norm_from_unit_margin L a ha hLow

end
end EMClassification
#print axioms EMClassification.horizon_actual_lower_bound_on_the_real_full_jacobian_produces_an_original_local_branch_with_the_written_inverse_derivative_bound
