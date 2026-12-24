import integration_tod3.SpinActualTheReflectedCopyChangesTheTrueOriginalOrderGrowingMaxwellRimByAtMostThreeTimesItsVanishingRegularizedAmplitude
import integration_tod3.SpinActualOneGenuineGrowingTraceAndTheOriginalPhysicalRadialMaxwellRemainderCloseAllItsTrueEndRims

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinRegularization SpinWeak RestHarmonic SwitchedFlux PairedGeometry EMClassification.PairedFlux
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {M I:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M}

def actualSpinPhysicalOriginalHalfSwitchedCurrent (U:Set M) (ρ:M→M) (k:Bool)
    (v t:M→ℝ) (E Z:M→SpaceModel) (x:M):SpaceModel:=by
  classical
  exact if x∈U then
    let u:=(if k then v (ρ x) else v x)^2
    let w:=(if k then v x else v (ρ x))^2
    (2*max (u-w) (t x*(u+w))) • E x-(u+w) • Z x
  else 0

theorem actual_spin_the_native_folded_current_tests_the_true_original_maxwell_fields_only_on_their_own_half
    (U:Set M) (ρ:M→M) (k:Bool) (v t s:M→ℝ) (E Z:M→SpaceModel) (x:M):
    actualDoubleSwitchedPairing (A:=A) (actualSpinPhysicalOriginalHalfSwitchedCurrent U ρ k v t E Z) s x=
      Set.indicator U (fun y=>pairedNormalFlux ((if k then v (ρ y) else v y)^2) ((if k then v y else v (ρ y))^2)
        (t y) (actualDoubleSwitchedPairing (A:=A) E s y) (actualDoubleSwitchedPairing (A:=A) Z s y)) x:=by
  classical
  by_cases h:x∈U
  · simp only [actualDoubleSwitchedPairing,actualSpinPhysicalOriginalHalfSwitchedCurrent,ite_eq_left h,
      Set.indicator_of_mem h,map_sub,map_smul,smul_eq_mul,pairedNormalFlux]
  · simp [actualDoubleSwitchedPairing,actualSpinPhysicalOriginalHalfSwitchedCurrent,h]

theorem actual_spin_outside_true_physical_support_both_the_original_spin_energy_current_and_the_regularized_fibre_square_are_known
    (F:ActualC30RMarkedSpinLift A) (τ s:M→ℝ) (ψ:∀x,F.PhysicalFiber x) (S:F.SmoothSection ψ)
    (τs:ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τp:∀x,0<τ x)
    (sm:∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym:∀p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (x:M) (off:x∉F.sectionSupport ψ):
    (F.markedSpinEnergyDivergenceField τ ψ τs τp S sm sym).pairing s x=0 ∧
      F.markedPhysicalSpinRegularizer τ ψ x ^ 2=τ x:=by
  have ξ:ψ x=F.realZero x:=not_ne_iff.mp (fun h=>off (subset_closure h))
  constructor
  · unfold RestActualSpatialDivergenceField.pairing
    change (fderiv ℝ (s ∘ (A.chart x).symm) (A.chart x x)) (F.markedSpinEnergyVector τ ψ x (A.chart x x))=0
    rw [F.actual_markedEnergyVector_zero_off_physical_spin_support τ ψ S (A.memSource x) off,map_zero]
  · unfold ActualC30RMarkedSpinLift.markedPhysicalSpinRegularizer
    rw [ξ,F.squaredNorm_realZero,source_f_square,zero_add,Real.sqrt_sq (τp _).le]

variable [ChartedSpace SpaceModel M] [Fintype I]

theorem actual_spin_both_real_folded_current_orders_of_every_compact_spin_test_have_zero_rim_on_every_marked_end_from_just_the_original_side_fields
    (D:ActualSpinEndHeightCover M I) (F:ActualC30RMarkedSpinLift A)
    (U:Set M) (ρ:M→M) (height:∀x∈U,D.height (ρ x)=D.height x) (t:M→ℝ)
    (tR:∀x∈U,0≤t x ∧ t x≤1) (E Z:M→SpaceModel)
    (bounded:∀i,∃C:ℝ,0≤C ∧ ∀ᶠx in D.markedEndFilter i,x∈U→|actualDoubleSwitchedPairing (A:=A) E D.height x|≤C ∧ |actualDoubleSwitchedPairing (A:=A) Z D.height x|≤C)
    (τ:M→ℝ) (τeven:∀x∈U,τ (ρ x)=τ x) (τlim:∀i,Tendsto τ (D.markedEndFilter i) (𝓝 0))
    (τs:ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τp:∀x,0<τ x)
    (sm:∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym:∀p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (ψ:∀x,F.PhysicalFiber x) (S:F.SmoothSection ψ) (K:IsCompact (F.sectionSupport ψ)) (i:I) (k:Bool):
    let v:=F.markedPhysicalSpinRegularizer τ ψ
    let j:=actualSpinPhysicalOriginalHalfSwitchedCurrent U ρ k v t E Z
    let J:=F.markedSpinEnergyDivergenceField τ ψ τs τp S sm sym
    Tendsto (actualDoubleCutoffSpinSwitchDifference j J D.height) (D.markedEndFilter i) (𝓝 0):=by
  intro v j J
  obtain ⟨h,H⟩:=(K.image D.height_smooth.continuous).bddAbove
  obtain ⟨C,cp,B⟩:=bounded i
  have n:∀x,D.height x>h→x∉F.sectionSupport ψ:=fun x xh hx=>(not_le_of_gt xh) (H ⟨x,hx,rfl⟩)
  have limit:Tendsto (fun x=>(6*C)*τ x) (D.markedEndFilter i) (𝓝 0):=by simpa only [mul_zero] using (τlim i).const_mul (6*C)
  have price:∀ᶠx in D.markedEndFilter i,|actualDoubleCutoffSpinSwitchDifference j J D.height x|≤6*C*τ x:=by
    filter_upwards [(actual_spin_the_true_total_height_escapes_on_each_individual_original_end D i).eventually_gt_atTop h,B] with x hx bx
    have Q:=actual_spin_outside_true_physical_support_both_the_original_spin_energy_current_and_the_regularized_fibre_square_are_known F τ D.height ψ S τs τp sm sym x (n x hx)
    unfold actualDoubleCutoffSpinSwitchDifference
    rw [show J.pairing D.height x=0 from Q.1,sub_zero,actual_spin_the_native_folded_current_tests_the_true_original_maxwell_fields_only_on_their_own_half]
    by_cases xU:x∈U
    · have V:=actual_spin_outside_true_physical_support_both_the_original_spin_energy_current_and_the_regularized_fibre_square_are_known F τ D.height ψ S τs τp sm sym (ρ x) (n _ (by rw [height x xU];exact hx))
      have a:v x^2=τ x:=Q.2
      have b:v (ρ x)^2=τ x:=V.2.trans (τeven x xU)
      rw [Set.indicator_of_mem xU]
      have legal:=actual_scalar_paired_small_tail_current_price (τ x) (τ x) (t x) _ _ C (τp _).le (τp _).le (tR x xU).1 (tR x xU).2 (bx xU).1 (bx xU).2
      have P:|pairedNormalFlux (τ x) (τ x) (t x) (actualDoubleSwitchedPairing (A:=A) E D.height x) (actualDoubleSwitchedPairing (A:=A) Z D.height x)|≤6*C*τ x:=legal.trans_eq (by ring)
      cases k <;> simpa only [Bool.false_eq_true,ite_false,ite_true,a,b] using P
    · rw [Set.indicator_of_notMem xU,abs_zero];exact mul_nonneg (mul_nonneg (by norm_num) cp) (τp _).le
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds limit (Eventually.of_forall fun _=>abs_nonneg _) price

#print axioms actual_spin_the_native_folded_current_tests_the_true_original_maxwell_fields_only_on_their_own_half
#print axioms actual_spin_outside_true_physical_support_both_the_original_spin_energy_current_and_the_regularized_fibre_square_are_known
#print axioms actual_spin_both_real_folded_current_orders_of_every_compact_spin_test_have_zero_rim_on_every_marked_end_from_just_the_original_side_fields
end
end EMClassification.Tod3.SpinEnd
