import TOD4_SCHAUDER_ACTUAL_CUTOFF_WEAK_HESSIAN
import TOD4_SCHAUDER_NEWTON_ACTUAL_ENERGY_TRANSFER_R2

/-! Original cutoff in the same H² graph space, with the local
Sobolev data merely restricted across the actual support. The
true cut value, gradient and Hessian are globally in L². -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff
noncomputable section

theorem actualGraph_local_L2_cutoff_product
    (Ω : Opens SpaceModel) (η u : SpaceModel→ℝ)
    (hη : SmoothLocalTest Ω η)
    (iu : MemLp u 2 ((volume : Measure SpaceModel).restrict Ω)) :
    MemLp (fun x=>η x*u x) 2 volume := by
  let U := (Ω : Set SpaceModel)
  let μ := (volume : Measure SpaceModel).restrict U
  let v := fun x=>η x*u x
  have hv : U.indicator v=v := by
    funext x
    by_cases hx : x∈U
    · rw [indicator_of_mem hx]
    · have z : η x=0 := image_eq_zero_of_notMem_tsupport (fun hp=>hx (hη.2.2 hp))
      rw [indicator_of_notMem hx]
      exact (by dsimp only [v]; rw [z,zero_mul])
  have vm : AEStronglyMeasurable v μ := hη.1.continuous.aestronglyMeasurable.mul iu.aestronglyMeasurable
  have vm₀ : AEStronglyMeasurable v volume := by
    rcases vm with ⟨w,hw,ew⟩
    have e : ∀ᵐ x ∂(volume : Measure SpaceModel),x∈U→v x=w x :=
      (ae_restrict_iff' Ω.isOpen.measurableSet).1 ew
    have A : U.indicator w=ᵐ[(volume : Measure SpaceModel)] v := by
      rw [←hv]
      filter_upwards [e] with x hx
      by_cases h : x∈U
      · rw [indicator_of_mem h,indicator_of_mem h,hx h]
      · rw [indicator_of_notMem h,indicator_of_notMem h]
    exact (hw.indicator Ω.isOpen.measurableSet).aestronglyMeasurable.congr A
  obtain ⟨B,hB,b⟩ := actualGraph_compact_smooth_real_bound η hη.1.continuous hη.2.1
  have H : Integrable (fun y=>‖u y‖^2) μ := (memLp_two_iff_integrable_sq_norm iu.aestronglyMeasurable).1 iu
  have J : Integrable (fun y=>‖v y‖^2) μ := (H.const_mul (B^2)).mono' (vm.norm.pow 2)
    (ae_of_all _ (fun x=>by
      change ‖‖η x*u x‖^2‖≤B^2*‖u x‖^2
      rw [Real.norm_of_nonneg (sq_nonneg _),norm_mul,Real.norm_eq_abs (η x),mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (b x) _) (sq_nonneg _)))
  have hEq : U.indicator (fun y=>‖v y‖^2)=fun y=>‖v y‖^2 := by
    funext x
    by_cases hx : x∈U
    · rw [indicator_of_mem hx]
    · have z : η x=0 := image_eq_zero_of_notMem_tsupport (fun hp=>hx (hη.2.2 hp))
      rw [indicator_of_notMem hx]
      simp [v,z]
  have E := (integrable_indicator_iff Ω.isOpen.measurableSet).2 J
  rw [hEq] at E
  exact (memLp_two_iff_integrable_sq_norm vm₀).2 E

theorem actualGraph_cutoff_value_gradient_Hessian_all_L2
    (Ω : Opens SpaceModel) (η u : SpaceModel→ℝ) (v : Ix3→SpaceModel→ℝ)
    (w : Ix3→Ix3→SpaceModel→ℝ) (hη : SmoothLocalTest Ω η) :
    let μ := (volume : Measure SpaceModel).restrict Ω
    MemLp u 2 μ → (∀ j,MemLp (v j) 2 μ) → (∀ i j,MemLp (w i j) 2 μ) →
    MemLp (actualGraphWeakCutValue η u) 2 volume ∧
      (∀ j,MemLp (actualGraphWeakCutGradient η u v j) 2 volume) ∧
      ∀ i j,MemLp (actualGraphWeakCutHessian η u v w i j) 2 volume := by
  intro μ iu iv iw
  have cut (f : SpaceModel→ℝ) (h : MemLp f 2 μ) := actualGraph_local_L2_cutoff_product Ω η f hη h
  have cutd (i : Ix3) (f : SpaceModel→ℝ) (h : MemLp f 2 μ) :=
    actualGraph_local_L2_cutoff_product Ω _ f (hη.directional (endUnitAxis i)) h
  have cutdd (i j : Ix3) (f : SpaceModel→ℝ) (h : MemLp f 2 μ) :=
    actualGraph_local_L2_cutoff_product Ω _ f ((hη.directional (endUnitAxis j)).directional (endUnitAxis i)) h
  exact ⟨cut u iu,fun j=>(cut (v j) (iv j)).add (cutd j u iu),
    fun i j=>((cut (w i j) (iw i j)).add (cutd i (v j) (iv j))).add
      ((cutd j (v i) (iv i)).add (cutdd i j u iu))⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_local_L2_cutoff_product
#print axioms EMClassification.Tod4.actualGraph_cutoff_value_gradient_Hessian_all_L2
