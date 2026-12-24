import integration_tod3.SpinActualGrowingSequenceSameFoldedSource
import integration_tod3.SpinActualMarkedGrowingRayAnnulus
import integration_tod3.SpinActualOneSidedWeightedRays

/-! The original distinguished ray reads the same growing spinor's
seed after a compact correction, with the exact marked weight.
No uniform correction-support radius is required. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinRegularization
open scoped Topology ContDiff BigOperators NNReal ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10800000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  {A : ActualSpatialMetricAtlas M}

theorem ActualSpinEndHeightCover.actual_marked_seed_weight_at_most_one
    (D : ActualSpinEndHeightCover M I) (x : M) :
    0<(D.markedWeight x:ℝ) ∧ (D.markedWeight x:ℝ)≤1 := by
  refine ⟨actual_physical_spinWeight_positive _ (D.height_nonnegative x),?_⟩
  change ((1+D.height x)^2)⁻¹≤1
  exact inv_le_one_of_one_le₀ (by nlinarith only [D.height_nonnegative x,sq_nonneg (D.height x)])

omit [Fintype I] in
theorem ActualSpinEndHeightCover.actual_original_ray_with_same_tag_and_depth_tends_to_marked_end
    (D : ActualSpinEndHeightCover M I) (i : I) (r : ℝ→M)
    (L : ∀ᶠ t in atTop,r t∈D.tail i ∧ D.depth i (r t)=t) :
    Tendsto r atTop (D.markedEndFilter i) := by
  apply Filter.tendsto_def.mpr
  intro S hS
  have J : ∀ᶠ x in D.markedEndFilter i,x∈S := hS
  obtain ⟨b,hb⟩ := (D.eventually_on_same_marked_end i (fun x=>x∈S)).mp J
  filter_upwards [L,eventually_ge_atTop b] with t K ht
  exact hb (r t) K.1 (K.2.symm ▸ ht)

variable [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]

theorem ActualMarkedOneSidedRays.actual_same_corrected_growing_spinor_preserves_prescribed_endpoint
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    {D : ActualSpinEndHeightCover M I} {W : Set M} {E : M→SpaceModel→Tangent}
    (C : ActualMarkedOneSidedRays (A:=A) D W E Y μ) (i : I)
    (F : ActualC30RMarkedSpinLift A) (ψ₀ : ∀ x,F.PhysicalFiber x)
    (ψ : ℕ→(∀ x,F.PhysicalFiber x)) (Λ : M→ℝ)
    (tag : ∀ a,∀ᶠ t in atTop,C.map (a,t)∈D.tail i ∧ D.depth i (C.map (a,t))=t)
    (same : ∀ n,∀ᶠ x in D.markedEndFilter i,ψ n x=ψ₀ x)
    (seed : ∀ᶠ x in D.markedEndFilter i,F.squaredNorm (ψ₀ x)=(Λ x)^2)
    (Λlim : ∀ a,Tendsto (fun t=>Λ (C.map (a,t))*Real.exp (-t)) atTop (𝓝 1))
    (Ed : ∀ a,IntegrableOn (fun t=>C.electric a t-1) (Ici C.s₀))
    (ε : ℕ→ℝ) (ε₀ : ∀ n,0<ε n) :
    let τ := fun n x=>ε n*(D.markedWeight x:ℝ)
    ∀ n a,Tendsto (fun t=>F.markedPhysicalSpinRegularizer (τ n) (ψ n) (C.map (a,t))/
      spinRayIntegratingFactor C.s₀ (C.electric a) t)
      atTop (𝓝 ((cylindricalB₀ C.s₀ (C.electric a))⁻¹)) := by
  intro τ n a
  have L := D.actual_original_ray_with_same_tag_and_depth_tends_to_marked_end i
    (fun t=>C.map (a,t)) (tag a)
  have tr : (fun t=>F.squaredNorm (ψ n (C.map (a,t))))=ᶠ[atTop]
      (fun t=>(Λ (C.map (a,t)))^2) := by
    filter_upwards [L.eventually (same n), L.eventually seed] with t P Q
    exact (congrArg F.squaredNorm P).trans Q
  have exp₀ : Tendsto (fun t : ℝ=>Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have T : Tendsto (fun t=>τ n (C.map (a,t))*Real.exp (-t)) atTop (𝓝 0) := by
    have U : Tendsto (fun t : ℝ=>ε n*Real.exp (-t)) atTop (𝓝 0) := by
      simpa only [mul_zero] using exp₀.const_mul (ε n)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds U
      (Eventually.of_forall ?_) (Eventually.of_forall ?_)
    · intro t
      exact mul_nonneg (mul_nonneg (ε₀ n).le (D.actual_marked_seed_weight_at_most_one _).1.le) (Real.exp_pos _).le
    · intro t
      change (ε n*(D.markedWeight (C.map (a,t)):ℝ))*Real.exp (-t)≤ε n*Real.exp (-t)
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
        (D.actual_marked_seed_weight_at_most_one _).2 (ε₀ n).le).trans_eq (mul_one _)) (Real.exp_pos _).le
  exact actual_growing_fixed_ray_regularizer_has_prescribed_endpoint (C.electricContinuous a)
    ((Ed a).mono_set Ioi_subset_Ici_self) tr (Λlim a) T

#print axioms ActualSpinEndHeightCover.actual_marked_seed_weight_at_most_one
#print axioms ActualSpinEndHeightCover.actual_original_ray_with_same_tag_and_depth_tends_to_marked_end
#print axioms ActualMarkedOneSidedRays.actual_same_corrected_growing_spinor_preserves_prescribed_endpoint
end
end EMClassification.Tod3.SpinEnd
