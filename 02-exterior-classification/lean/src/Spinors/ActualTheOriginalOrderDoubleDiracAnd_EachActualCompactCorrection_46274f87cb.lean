import integration_tod3.SpinActualTheTwoGenuineOrdersOfTheCompactFoldedMaxwellCurrentVanishOnEveryPhysicalEndWithoutAnyMaxwellReflectionLaw

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinRegularization SpinWeak RestHarmonic SwitchedFlux PairedGeometry EMClassification.PairedFlux
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000

variable {M I:Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M] [Fintype I] {A:ActualSpatialMetricAtlas M}

theorem actual_spin_a_physical_test_supported_in_the_original_side_and_a_compact_set_has_no_growing_copy_and_pays_the_true_folded_rim_at_each_marked_end
    (D:ActualSpinEndHeightCover M I) (F:ActualC30RMarkedSpinLift A) (U:Set M) (ρ:M→M)
    (maps:∀x∈U,ρ x∉U) (height:∀x∈U,D.height (ρ x)=D.height x)
    (t:M→ℝ) (tR:∀x∈U,t x≤1) (E Z:M→SpaceModel)
    (τ:M→ℝ) (τeven:∀x∈U,τ (ρ x)=τ x) (τlim:∀i,Tendsto τ (D.markedEndFilter i) (𝓝 0))
    (τs:ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τp:∀x,0<τ x)
    (sm:∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym:∀p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (ψ:∀x,F.PhysicalFiber x) (S:F.SmoothSection ψ) (K:Set M) (kc:IsCompact K) (supp:F.sectionSupport ψ⊆U∪K)
    (i:I) (side:(∀ᶠx in D.markedEndFilter i,x∈U) ∨ (∀ᶠx in D.markedEndFilter i,x∉U))
    (C:ℝ) (cb:∀ᶠx in D.markedEndFilter i,x∈U→|actualDoubleSwitchedPairing (A:=A) E D.height x|≤C ∧ |actualDoubleSwitchedPairing (A:=A) Z D.height x|≤C):
    let v:=F.markedPhysicalSpinRegularizer τ ψ
    let j:=actualSpinPhysicalOriginalHalfSwitchedCurrent U ρ false v t E Z
    let J:=F.markedSpinEnergyDivergenceField τ ψ τs τp S sm sym
    ((∀ᶠx in D.markedEndFilter i,x∈U)→Tendsto (fun x=>pairedNormalFlux (v x^2) 0 (t x) (actualDoubleSwitchedPairing (A:=A) E D.height x) (actualDoubleSwitchedPairing (A:=A) Z D.height x)-J.pairing D.height x) (D.markedEndFilter i) (𝓝 0))→
    Tendsto (actualDoubleCutoffSpinSwitchDifference j J D.height) (D.markedEndFilter i) (𝓝 0):=by
  intro v j J single
  obtain ⟨h,H⟩:=(kc.image D.height_smooth.continuous).bddAbove
  have off (x:M) (xu:x∉U) (xh:h<D.height x):x∉F.sectionSupport ψ:=by
    intro z
    exact (not_le_of_gt xh) (H ⟨x,(supp z).resolve_left xu,rfl⟩)
  have high:∀ᶠx in D.markedEndFilter i,h<D.height x:=(actual_spin_the_true_total_height_escapes_on_each_individual_original_end D i).eventually_gt_atTop _
  rcases side with yes|no
  · let e:=fun x=>actualDoubleSwitchedPairing (A:=A) E D.height x
    let z:=fun x=>actualDoubleSwitchedPairing (A:=A) Z D.height x
    let a:=fun x=>pairedNormalFlux (v x^2) 0 (t x) (e x) (z x)-J.pairing D.height x
    let b:=actualDoubleCutoffSpinSwitchDifference j J D.height
    have lim:Tendsto (fun x=>(3*C)*τ x) (D.markedEndFilter i) (𝓝 0):=by simpa only [mul_zero] using (τlim i).const_mul (3*C)
    have price:∀ᶠx in D.markedEndFilter i,|b x-a x|≤3*C*τ x:=by
      filter_upwards [yes,high,cb] with x xu xh c
      have raw:=actual_spin_outside_true_physical_support_both_the_original_spin_energy_current_and_the_regularized_fibre_square_are_known F τ D.height ψ S τs τp sm sym (ρ x) (off _ (maps x xu) (by rw [height x xu];exact xh))
      have w:v (ρ x)^2=τ x:=raw.2.trans (τeven x xu)
      change |(actualDoubleSwitchedPairing (A:=A) (actualSpinPhysicalOriginalHalfSwitchedCurrent U ρ false v t E Z) D.height x-J.pairing D.height x)-(pairedNormalFlux (v x^2) 0 (t x) (e x) (z x)-J.pairing D.height x)|≤_
      rw [sub_sub_sub_cancel_right,actual_spin_the_native_folded_current_tests_the_true_original_maxwell_fields_only_on_their_own_half,Set.indicator_of_mem xu]
      change |pairedNormalFlux (v x^2) (v (ρ x)^2) (t x) (e x) (z x)-pairedNormalFlux (v x^2) 0 (t x) (e x) (z x)|≤_
      rw [w]
      apply (actual_spin_growing_order_switch_changes_by_only_the_other_half_square_at_every_original_point _ _ _ _ _ (sq_nonneg _) (τp x).le (tR x xu)).trans
      exact mul_le_mul_of_nonneg_right (by have r:=c xu;change |e x|≤C ∧ |z x|≤C at r;linarith only [r.1,r.2]) (τp _).le
    have err:Tendsto (fun x=>b x-a x) (D.markedEndFilter i) (𝓝 0):=by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp only [Real.norm_eq_abs]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim (Eventually.of_forall fun _=>abs_nonneg _) price
    have src:Tendsto a (D.markedEndFilter i) (𝓝 0):=single yes
    simpa only [sub_add_cancel,add_zero] using err.add src
  · apply tendsto_const_nhds.congr'
    filter_upwards [no,high] with x xu xh
    have raw:=actual_spin_outside_true_physical_support_both_the_original_spin_energy_current_and_the_regularized_fibre_square_are_known F τ D.height ψ S τs τp sm sym x (off _ xu xh)
    change 0=actualDoubleSwitchedPairing (A:=A) (actualSpinPhysicalOriginalHalfSwitchedCurrent U ρ false v t E Z) D.height x-J.pairing D.height x
    rw [actual_spin_the_native_folded_current_tests_the_true_original_maxwell_fields_only_on_their_own_half,Set.indicator_of_notMem xu,show J.pairing D.height x=0 from raw.1,sub_zero]

omit [ChartedSpace SpaceModel M] in
theorem actual_spin_the_corrected_growing_spinor_has_its_entire_support_in_the_original_side_plus_its_actual_compact_correction
    (F:ActualC30RMarkedSpinLift A) (U:Set M) (ψ η:∀x,F.PhysicalFiber x)
    (supp:F.sectionSupport ψ⊆U):
    F.sectionSupport (F.sectionAdd ψ η)⊆U∪F.sectionSupport η:=by
  have core:F.sectionSupport (F.sectionAdd ψ η)⊆F.sectionSupport ψ∪F.sectionSupport η:=by
    apply closure_minimal _ (isClosed_closure.union isClosed_closure)
    intro x hx
    by_contra h
    have p:x∉F.sectionSupport ψ:=fun q=>h (Or.inl q)
    have q:x∉F.sectionSupport η:=fun y=>h (Or.inr y)
    have v:ψ x=F.realZero x:=not_ne_iff.mp (fun z=>p (subset_closure z))
    exact hx ((actual_marked_sectionAdd_agrees_off_real_compact_correction F ψ η q).trans v)
  exact core.trans (fun _ h=>h.elim (fun a=>Or.inl (supp a)) Or.inr)

#print axioms actual_spin_a_physical_test_supported_in_the_original_side_and_a_compact_set_has_no_growing_copy_and_pays_the_true_folded_rim_at_each_marked_end
#print axioms actual_spin_the_corrected_growing_spinor_has_its_entire_support_in_the_original_side_plus_its_actual_compact_correction
end
end EMClassification.Tod3.SpinEnd
