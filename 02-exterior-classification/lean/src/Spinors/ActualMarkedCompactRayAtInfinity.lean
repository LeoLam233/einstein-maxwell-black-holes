import integration_tod3.SpinActualCompactPairedTailCancellation
import integration_tod3.SpinActualMarkedVanishingCutoff
import integration_tod3.SpinEndRead

/-! The limiting integrating-factor amplitude of the exact compact
test is zero on each original marked ray. Its height is the same
physical height that defines the cutoff and the regularizing weight. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinRegularization
open scoped Topology NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {M I : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I]
  {A : ActualSpatialMetricAtlas M}

theorem actual_marked_compact_test_has_zero_original_ray_amplitude
    (D : ActualSpinEndHeightCover M I) (F : ActualC30RMarkedSpinLift A)
    (ψ : ∀ x,F.PhysicalFiber x) (ψK : IsCompact (F.sectionSupport ψ)) (n : ℕ)
    (ray : ℝ→M) (H : ∀ᶠ t in atTop,D.height (ray t)=t)
    (s₀ : ℝ) (E : ℝ→ℝ) (Ec : Continuous E)
    (Edev : IntegrableOn (fun t=>E t-1) (Ioi s₀)) :
    let τ := D.markedRegularizer n
    let v := F.markedPhysicalSpinRegularizer τ ψ
    Tendsto (fun t=>v (ray t)/spinRayIntegratingFactor s₀ E t) atTop (𝓝 0) := by
  intro τ v
  let amp := fun t=>Real.sqrt (F.squaredNorm (ψ (ray t)))
  obtain ⟨B,Bρ⟩ := (ψK.image D.height_smooth.continuous).bddAbove
  have off : ∀ᶠ t in atTop,ray t∉F.sectionSupport ψ := by
    filter_upwards [H,eventually_gt_atTop B] with t hT tB
    intro p
    have q := Bρ (show D.height (ray t)∈D.height '' F.sectionSupport ψ from ⟨ray t,p,rfl⟩)
    rw [hT] at q
    exact tB.not_ge q
  have zero : ∀ᶠ t in atTop,amp t*Real.exp (-t)=0 := off.mono fun t ht=>by
    have z : ψ (ray t)=F.realZero (ray t) :=
      not_ne_iff.mp (fun h=>ht (subset_closure h))
    unfold amp
    rw [z,F.squaredNorm_realZero,Real.sqrt_zero,zero_mul]
  have A : Tendsto (fun t=>amp t*Real.exp (-t)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (show (fun t=>amp t*Real.exp (-t))=ᶠ[atTop](fun _=>0) from zero).symm
  let a := (actualC30RSpinCutoffScale n)⁻¹
  have a₀ : 0≤a := by unfold a actualC30RSpinCutoffScale; positivity
  have E₀ : Tendsto (fun t : ℝ=>Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have T : Tendsto (fun t=>τ (ray t)*Real.exp (-t)) atTop (𝓝 0) := by
    have L := E₀.const_mul a
    rw [mul_zero] at L
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds L
      (Eventually.of_forall fun t=>mul_nonneg (D.actual_markedRegularizer_positive n (ray t)).le
        (Real.exp_nonneg _)) ?_
    filter_upwards [H,eventually_ge_atTop (0:ℝ)] with t ht t₀
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    change a*((1+D.height (ray t))^2)⁻¹≤a
    rw [ht]
    apply mul_le_of_le_one_right a₀
    have Q : 0<(1+t)^2 := sq_pos_of_pos (by linarith only [t₀])
    exact (inv_le_one₀ Q).2 (by nlinarith only [t₀,sq_nonneg t])
  have L := actual_cylindrical_amplitude (amp:=amp) (τ:=τ ∘ ray) Ec Edev A T
  simp only [zero_pow (show (2:ℕ)≠0 by decide),f,zero_add,Real.sqrt_zero,zero_div] at L
  apply L.congr
  intro t
  have q : (amp t)^2=F.squaredNorm (ψ (ray t)) :=
    Real.sq_sqrt (F.actual_marked_squaredNorm_nonnegative (ψ (ray t)))
  change Real.sqrt (Real.sqrt ((amp t)^2+(τ (ray t))^2))/spinRayIntegratingFactor s₀ E t=_
  rw [q]
  rfl

#print axioms actual_marked_compact_test_has_zero_original_ray_amplitude
end
end EMClassification.Tod3.SpinEnd