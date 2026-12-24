import TOD4_GRAPH_ACTUAL_FILLING_WRITTEN_CUBE_GRADIENT_R2
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The actual cube mesh is fixed for every height in the
physical family. The three real coordinate derivatives are the
ordinary axes of the same smooth written native scalar. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory TopologicalSpace
open EMClassification.Tod3.SpinWeak EMClassification.Tod3.SpinClifford EMClassification.Tod3.SpinCompactness
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section

theorem actualFilling_native_cube_finite_rank_for_original_written_family
    {I : Type*} (a b c L : ℝ) (L0 : 0<L)
    (u : I→SpaceModel→ℝ) (U : ∀ i,ContDiff ℝ ∞ (u i)) (K : ∀ i,HasCompactSupport (u i))
    (C : ℝ) (C0 : 0≤C)
    (bound : ∀ j,
      (∫ x,(chartDirectional (endUnitAxis 0) (u j) x)^2)+
      (∫ x,(chartDirectional (endUnitAxis 1) (u j) x)^2)+
      (∫ x,(chartDirectional (endUnitAxis 2) (u j) x)^2) ≤ C) :
    let R := cubeCell a b c L
    let μ := cubeLebesgue.restrict R
    ∃ v : I→RealL2 μ,
      (∀ j,(v j : CubePoint→ℝ)=ᵐ[μ] (u j ∘ actualSpaceCubeCL.symm)) ∧
      ∀ δ>0,∃ M : Submodule ℝ (RealL2 μ),∃ _ : FiniteDimensional ℝ M,
      ∀ j,∃ y : M,‖v j-(y:RealL2 μ)‖≤δ := by
  classical
  intro R μ
  let W := actualSpaceCubeCL
  let f := fun j=>u j ∘ W.symm
  let d := fun j (i : Ix3)=>chartDirectional (cubeCoordinate i) (f j)
  let S := ((Icc a (a+L)) ×ˢ (Icc b (b+L))) ×ˢ (Icc c (c+L))
  have Sc : IsCompact S := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have RS : R⊆S := fun y hy=>⟨⟨Ioc_subset_Icc_self hy.1.1,Ioc_subset_Icc_self hy.1.2⟩,
    Ioc_subset_Icc_self hy.2⟩
  have RM : MeasurableSet R := (measurableSet_Ioc.prod measurableSet_Ioc).prod measurableSet_Ioc
  let _ : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ,actual_cubeCell_volume]; finiteness⟩
  have fC (j : I) : ContDiff ℝ ∞ (f j) := (U j).comp W.symm.contDiff
  have dC (j : I) (i : Ix3) : Continuous (d j i) :=
    ((fC j).fderiv_right (m:=0) (by simp)).continuous.clm_apply continuous_const
  have M (j : I) : MemLp (f j) 2 μ := by
    obtain ⟨T,HT⟩ := Sc.exists_bound_of_continuousOn (fC j).continuous.continuousOn
    exact MemLp.of_bound (fC j).continuous.measurable.aestronglyMeasurable T
      ((ae_restrict_mem RM).mono (fun y hy=>HT y (RS hy)))
  let v := fun j=>(M j).toLp (f j)
  have vr (j : I) : (v j : CubePoint→ℝ)=ᵐ[μ] f j := (M j).coeFn_toLp
  refine ⟨v,vr,?_⟩
  let tr := fun j x y z=>f j ((x,y),z)
  let dr := fun j (i : Ix3) x y z=>d j i ((x,y),z)
  have axis0 (j : I) (x y z : ℝ) : HasDerivAt (fun t=>tr j t y z) (dr j 0 x y z) x := by
    have t := (((hasDerivAt_id x).prodMk (hasDerivAt_const x y)).prodMk (hasDerivAt_const x z))
    have D := ((fC j).differentiable (by simp) ((x,y),z)).hasFDerivAt.comp_hasDerivAt x t
    simpa only [Function.comp_def,id,tr,dr,d,chartDirectional,cubeCoordinate_zero,cubeDirectionX] using D
  have axis1 (j : I) (x y z : ℝ) : HasDerivAt (fun t=>tr j x t z) (dr j 1 x y z) y := by
    have t := (((hasDerivAt_const y x).prodMk (hasDerivAt_id y)).prodMk (hasDerivAt_const y z))
    have D := ((fC j).differentiable (by simp) ((x,y),z)).hasFDerivAt.comp_hasDerivAt y t
    simpa only [Function.comp_def,id,tr,dr,d,chartDirectional,cubeCoordinate_one,cubeDirectionY] using D
  have axis2 (j : I) (x y z : ℝ) : HasDerivAt (fun t=>tr j x y t) (dr j 2 x y z) z := by
    have t := (((hasDerivAt_const z x).prodMk (hasDerivAt_const z y)).prodMk (hasDerivAt_id z))
    have D := ((fC j).differentiable (by simp) ((x,y),z)).hasFDerivAt.comp_hasDerivAt z t
    simpa only [Function.comp_def,id,tr,dr,d,chartDirectional,cubeCoordinate_two,cubeDirectionZ] using D
  have price (j : I) :
      (∫ x in R,(d j 0 x)^2 ∂cubeLebesgue)+
      (∫ x in R,(d j 1 x)^2 ∂cubeLebesgue)+
      (∫ x in R,(d j 2 x)^2 ∂cubeLebesgue)≤C := by
    have e (i : Ix3) := actualFilling_real_cube_axis_integral_same_written_price
      (u j) (U j) (K j) R i
    exact (add_le_add (add_le_add (e 0) (e 1)) (e 2)).trans (bound j)
  exact actualFilling_uniform_true_cube_rank_for_every_height a b c L L0 C C0
    tr (fun j=>dr j 0) (fun j=>dr j 1) (fun j=>dr j 2)
    (fun j=>(fC j).continuous) (fun j=>dC j 0) (fun j=>dC j 1) (fun j=>dC j 2)
    axis0 axis1 axis2 v vr price

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_native_cube_finite_rank_for_original_written_family