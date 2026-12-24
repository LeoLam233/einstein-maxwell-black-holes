import TOD2_CORNER_GNC_ACTUAL_RICCI_TIME_VARIATION_R2
import TOD2_CORNER_GNC_TRUE_RADIAL_TAYLOR_CLOSURE_R2
import TOD2_REALIZATION_ORIGINAL_PHYSICAL_EQUATION_CONTINUITY_R4

/-! Real smooth radial Taylor coefficients on the actual GNC
chart: commute any genuine tangential derivative through an
arbitrary number of radial words. No independent jet package. -/
namespace EMClassification.WedgeEdge
open Set Filter Function
open EMClassification.Tod3.ChartCovariance EMClassification.ConverseGlue
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

def gncActualRealRadialWord : ℕ→(SpaceTimeModel→ℝ)→SpaceTimeModel→ℝ
  | 0,f => f
  | n+1,f => fun x=>chartPartial (gncActualRealRadialWord n f) x 1

theorem gnc_actual_radial_word_smoothOn
    (f:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (F:ContDiffOn ℝ ∞ f O) (n:ℕ) :
    ContDiffOn ℝ ∞ (gncActualRealRadialWord n f) O := by
  induction n with
  | zero => exact F
  | succ n ih =>
    intro x hx
    exact (converse_actual_chart_partial_smooth _ x (ih.contDiffAt (o.mem_nhds hx)) 1).contDiffWithinAt

theorem gnc_actual_radial_word_commutes_with_coordinate_derivative
    (f:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (F:ContDiffOn ℝ ∞ f O) (n:ℕ) (k:Ix4) :
    EqOn (fun x=>chartPartial (gncActualRealRadialWord n f) x k)
      (gncActualRealRadialWord n (fun x=>chartPartial f x k)) O := by
  induction n with
  | zero => exact fun _ _=>rfl
  | succ n ih =>
    intro x hx
    have H : ContDiffAt ℝ 2 (gncActualRealRadialWord n f) x :=
      ((gnc_actual_radial_word_smoothOn f O o F n).contDiffAt (o.mem_nhds hx)).of_le (by simp)
    have E : (fun z=>chartPartial (gncActualRealRadialWord n f) z k)
        =ᶠ[𝓝 x] gncActualRealRadialWord n (fun z=>chartPartial f z k) :=
      (show ∀ᶠ z in 𝓝 x,z∈O from o.mem_nhds hx).mono ih
    change chartPartial (fun y=>chartPartial (gncActualRealRadialWord n f) y 1) x k=
      chartPartial (gncActualRealRadialWord n (fun z=>chartPartial f z k)) x 1
    rw [actual_scalarChartPartial_second_symm _ _ H k 1]
    exact congrArg (fun L:SpaceTimeModel→L[ℝ]ℝ=>L (eAxis 1)) E.fderiv_eq

theorem gnc_actual_real_radial_slot_is_true_affine_derivative
    (f:SpaceTimeModel→ℝ) (x:SpaceTimeModel) (r:ℝ)
    (D:DifferentiableAt ℝ f (gncRadialAffine x r)) :
    chartPartial f (gncRadialAffine x r) 1=deriv (fun t=>f (gncRadialAffine x t)) r := by
  have H := (D.hasFDerivAt.comp r (gnc_actual_radial_affine_derivative x r).hasFDerivAt).hasDerivAt
  have K := H.deriv
  change deriv (fun t=>f (gncRadialAffine x t)) r=
    fderiv ℝ f (gncRadialAffine x r) ((ContinuousLinearMap.toSpanSingleton ℝ (eAxis 1)) 1) at K
  simpa only [chartPartial,ContinuousLinearMap.toSpanSingleton_apply,one_smul] using K.symm

theorem gnc_actual_real_radial_word_reads_iteratedDeriv
    (f:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O) (F:ContDiffOn ℝ ∞ f O)
    (x:SpaceTimeModel) (n:ℕ) (r:ℝ) (hr:gncRadialAffine x r∈O) :
    gncActualRealRadialWord n f (gncRadialAffine x r)=
      iteratedDeriv n (fun t=>f (gncRadialAffine x t)) r := by
  induction n generalizing r with
  | zero => simp [gncActualRealRadialWord]
  | succ n ih =>
    have a : Continuous (gncRadialAffine x) := by
      unfold gncRadialAffine
      exact continuous_const.add (continuous_id.smul continuous_const)
    have nb : ∀ᶠ t in 𝓝 r,gncRadialAffine x t∈O :=
      (o.preimage a).mem_nhds hr
    have E : (fun t=>gncActualRealRadialWord n f (gncRadialAffine x t)) =ᶠ[𝓝 r]
        iteratedDeriv n (fun t=>f (gncRadialAffine x t)) := nb.mono fun t ht=>ih t ht
    have D : DifferentiableAt ℝ (gncActualRealRadialWord n f) (gncRadialAffine x r) :=
      ((gnc_actual_radial_word_smoothOn f O o F n).contDiffAt (o.mem_nhds hr)).differentiableAt (by simp)
    change chartPartial (gncActualRealRadialWord n f) (gncRadialAffine x r) 1=_
    rw [gnc_actual_real_radial_slot_is_true_affine_derivative _ _ _ D,
      iteratedDeriv_succ,E.deriv_eq]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_radial_word_smoothOn
#print axioms EMClassification.WedgeEdge.gnc_actual_radial_word_commutes_with_coordinate_derivative
#print axioms EMClassification.WedgeEdge.gnc_actual_real_radial_word_reads_iteratedDeriv
