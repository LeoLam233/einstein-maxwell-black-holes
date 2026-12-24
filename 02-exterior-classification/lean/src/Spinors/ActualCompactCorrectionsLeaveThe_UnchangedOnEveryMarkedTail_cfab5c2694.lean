import integration_tod3.SpinActualGrowingSequenceSameFoldedSource
import integration_tod3.SpinActualUnreflectedGrowingRim

namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory Tod4 SpinClifford SpinRegularization SpinWeak RestHarmonic SwitchedFlux PairedGeometry
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5700000
variable {M I:Type*} [TopologicalSpace M] {A:ActualSpatialMetricAtlas M}

def actualOneOriginalGrowingEndRim (F:ActualC30RMarkedSpinLift A) (τ t:M→ℝ) (E Z:RestActualSpatialDivergenceField A)
    (τs:ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τp:∀x,0<τ x) (ts:restActualSpatialWrittenSmooth A t)
    (sm:∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym:∀p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (tr:∀p q x,x∈(A.chart p).source∩(A.chart q).source→ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (ψ:∀x,F.PhysicalFiber x) (S:F.SmoothSection ψ) (h:M→ℝ) (x:M):ℝ:=
  let v:=F.markedPhysicalSpinRegularizer τ ψ
  let J:=F.markedSpinEnergyDivergenceField τ ψ τs τp S sm sym
  let W:=actualPairedWrittenPhysicalSwitch v (fun _=>0) t (F.actual_marked_positive_regularizer_written_smooth τ ψ τs τp S).1
    (fun _=>contDiffOn_const) ts E Z sym tr
  actualPhysicalPairedCutoffBoundary W J (actualZeroSpatialDivergenceField A) h x

theorem actual_spin_same_germ_and_Dirac_at_an_original_point_give_exactly_the_same_full_real_Maxwell_spin_flux
    (F:ActualC30RMarkedSpinLift A) (τ t:M→ℝ) (E Z:RestActualSpatialDivergenceField A)
    (τs:ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τp:∀x,0<τ x) (ts:restActualSpatialWrittenSmooth A t)
    (sm:∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym:∀p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (tr:∀p q x,x∈(A.chart p).source∩(A.chart q).source→ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (ψ ξ:∀x,F.PhysicalFiber x) (S:F.SmoothSection ψ) (V:F.SmoothSection ξ) (h:M→ℝ) (x:M)
    (same:∀ᶠ z in 𝓝 x,ψ z=ξ z) (dir:F.physicalDirac ψ x=F.physicalDirac ξ x):
    actualOneOriginalGrowingEndRim F τ t E Z τs τp ts sm sym tr ψ S h x=
      actualOneOriginalGrowingEndRim F τ t E Z τs τp ts sm sym tr ξ V h x := by
  let p:=A.chart x
  let y:=p x
  have yt:y∈p.target:=p.map_source (A.memSource x)
  have xy:p.symm y=x:=p.left_inv (A.memSource x)
  have lim:Tendsto p.symm (𝓝 y) (𝓝 x):=xy ▸ p.continuousAt_symm yt
  have wij:F.writtenSection ψ x=ᶠ[𝓝 y] F.writtenSection ξ x:=by
    filter_upwards [p.open_target.eventually_mem yt,lim.eventually same] with z hz hi
    unfold ActualC30RMarkedSpinLift.writtenSection
    rw [dite_eq_left hz,dite_eq_left hz,hi]
  have dij:F.chartDirac x (F.writtenSection ψ x) y=F.chartDirac x (F.writtenSection ξ x) y:=by
    rw [←F.physicalDirac_writtenSection_is_actual_written_operator ψ sm (F.smooth_is_C1 S) x yt,
      ←F.physicalDirac_writtenSection_is_actual_written_operator ξ sm (F.smooth_is_C1 V) x yt]
    unfold ActualC30RMarkedSpinLift.writtenSection
    rw [dite_eq_left yt,dite_eq_left yt,show F.physicalDirac ψ (p.symm y)=F.physicalDirac ξ (p.symm y) by rw [xy]; exact dir]
  have grad:F.markedNormCoordinateGradient ψ x y=F.markedNormCoordinateGradient ξ x y:=by
    rw [F.markedNormCoordinateGradient_true_inverse_metric_read ψ S x yt,F.markedNormCoordinateGradient_true_inverse_metric_read ξ V x yt]
    have g:(fun z=>sqSpin (F.writtenSection ψ x z))=ᶠ[𝓝 y](fun z=>sqSpin (F.writtenSection ξ x z)):=wij.fun_comp sqSpin
    have r:normCutSpatialPartial (fun z=>sqSpin (F.writtenSection ψ x z)) y=normCutSpatialPartial (fun z=>sqSpin (F.writtenSection ξ x z)) y:=by
      funext i
      unfold normCutSpatialPartial
      rw [g.fderiv_eq]
    rw [r]
  have cur:F.markedDiracBilinearCurrent ψ x y=F.markedDiracBilinearCurrent ξ x y:=by
    funext j
    simp only [ActualC30RMarkedSpinLift.markedDiracBilinearCurrent,dij,wij.eq_of_nhds]
  have z0:ψ x=ξ x:=Filter.Eventually.self_of_nhds (p:=fun z=>ψ z=ξ z) same
  have vz:F.markedPhysicalSpinRegularizer τ ψ x=F.markedPhysicalSpinRegularizer τ ξ x:=by simp only [ActualC30RMarkedSpinLift.markedPhysicalSpinRegularizer,z0]
  have v:F.markedSpinEnergyVector τ ψ x y=F.markedSpinEnergyVector τ ξ x y:=by
    unfold ActualC30RMarkedSpinLift.markedSpinEnergyVector
    rw [show (A.chart x).symm y=x from xy,vz,grad,cur]
  unfold actualOneOriginalGrowingEndRim actualPhysicalPairedCutoffBoundary
  dsimp only
  have left:=actual_paired_physical_height_scalar_read_in_native_coordinates (F.markedPhysicalSpinRegularizer τ ψ) (fun _=>0) t h
    (F.actual_marked_positive_regularizer_written_smooth τ ψ τs τp S).1 (fun _=>contDiffOn_const) ts E Z sym tr x
  have right:=actual_paired_physical_height_scalar_read_in_native_coordinates (F.markedPhysicalSpinRegularizer τ ξ) (fun _=>0) t h
    (F.actual_marked_positive_regularizer_written_smooth τ ξ τs τp V).1 (fun _=>contDiffOn_const) ts E Z sym tr x
  rw [left,right,vz]
  unfold RestActualSpatialDivergenceField.pairing
  change _-((fderiv ℝ (h ∘ p.symm) y) (F.markedSpinEnergyVector τ ψ x y)+_)=_-((fderiv ℝ (h ∘ p.symm) y) (F.markedSpinEnergyVector τ ξ x y)+_)
  rw [v]

theorem actual_spin_a_compact_correction_agrees_with_all_true_unchanged_seed_rims_near_every_original_end
    [Fintype I] [ChartedSpace SpaceModel M] (D:ActualSpinEndHeightCover M I) (F:ActualC30RMarkedSpinLift A)
    (τ t:M→ℝ) (E Z:RestActualSpatialDivergenceField A)
    (τs:ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τp:∀x,0<τ x) (ts:restActualSpatialWrittenSmooth A t)
    (sm:∀p q,ContDiffOn ℝ ∞ (A.transition p q) (A.spinOverlap p q))
    (sym:∀p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (tr:∀p q x,x∈(A.chart p).source∩(A.chart q).source→ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (ψ η:∀x,F.PhysicalFiber x) (S:F.SmoothSection ψ) (U:F.SmoothSection η) (V:F.SmoothSection (F.sectionAdd ψ η))
    (K:IsCompact (F.sectionSupport η)) (i:I):
    actualOneOriginalGrowingEndRim F τ t E Z τs τp ts sm sym tr (F.sectionAdd ψ η) V D.height=ᶠ[D.markedEndFilter i]
      actualOneOriginalGrowingEndRim F τ t E Z τs τp ts sm sym tr ψ S D.height := by
  obtain ⟨R,H⟩ := (K.image D.height_smooth.continuous).bddAbove
  apply (D.eventually_on_same_marked_end i _).2
  refine ⟨max 3 (R+1),fun x hx high=>?_⟩
  have atEnd:D.height x=D.depth i x:=by
    rw [D.height_on_end i hx,actual_spin_depth_profile_far _ ((by norm_num : (2:ℝ)≤3).trans ((le_max_left _ _).trans high))]
  have off:x∉F.sectionSupport η:=by
    intro mem
    have small:=H (show D.height x∈D.height '' F.sectionSupport η from ⟨x,mem,rfl⟩)
    rw [atEnd] at small
    linarith only [small,(le_max_right (3:ℝ) (R+1)).trans high]
  have op:∀ᶠ z in 𝓝 x,z∈(F.sectionSupport η)ᶜ:=isOpen_compl_iff.mpr isClosed_closure |>.eventually_mem off
  exact actual_spin_same_germ_and_Dirac_at_an_original_point_give_exactly_the_same_full_real_Maxwell_spin_flux F τ t E Z τs τp ts sm sym tr _ _ V S D.height x
    (op.mono (fun _ hz=>actual_marked_sectionAdd_agrees_off_real_compact_correction F ψ η hz))
    (actual_marked_corrected_growth_same_far_dirac_fibre F ψ η S U off)

#print axioms actual_spin_same_germ_and_Dirac_at_an_original_point_give_exactly_the_same_full_real_Maxwell_spin_flux
#print axioms actual_spin_a_compact_correction_agrees_with_all_true_unchanged_seed_rims_near_every_original_end
end
end EMClassification.Tod3.SpinEnd