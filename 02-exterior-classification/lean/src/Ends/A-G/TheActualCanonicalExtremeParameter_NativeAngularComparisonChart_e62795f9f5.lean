import C30RSeatEndsTheTrueChargedGaussianLaunchGivesItsActualCompactSafeDiagonalSwitchJetOverEveryUnboundedTimeLineOfItsPhysicalParameterAndRatioAnnulusR5
import C30RTod5TheActualStationaryDegeneratePowerGraphsHaveBothStrictPhysicalCurvatureMarginsOnTheRealRatioBandR4
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix Tod4 Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance
open scoped BigOperators Matrix Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "A2" => (ℝ×ℝ)
local notation "u₀" => (((1:ℝ),0):A2)
local notation "u₁" => (((0:ℝ),1):A2)

private theorem write_the_genuine_comparison_screen_on_both_angular_columns (g:A2→L[ℝ]A2→L[ℝ]ℝ)(u v:A2):
 g u v=u.1*v.1*g u₀ u₀+u.1*v.2*g u₀ u₁+u.2*v.1*g u₁ u₀+u.2*v.2*g u₁ u₁:=by
 have decomp(w:A2):w=w.1 • u₀+w.2 • u₁:=by ext <;>simp
 conv_lhs => rw [decomp u,decomp v]
 simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul];ring


/-- Matrix of a physical angular bilinear form on the two native columns. -/
def originalCountedBarrierScreenMatrix (g:A2→L[ℝ]A2→L[ℝ]ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![g u₀ u₀,g u₀ u₁;g u₁ u₀,g u₁ u₁]
theorem the_exact_canonical_stationary_scaled_matrix_of_the_true_extreme_end_is_the_degenerate_graph_matrix_with_its_own_changed_screen_and_normal_factor
    (g:A2→L[ℝ]A2→L[ℝ]ℝ)(Γ r:ℝ)(w V:A2)(s a b ψ:ℝ):
    let L:=actualExtremeSharpCanonicalAngularWeight s (g V V) a b ψ
    let G:=L • c30rTod5NativeSharpEndScreen g V ((1-s)/(1+s))
    (fun i j:Ix4=>originalExtremeSharpHorizonSlot g Γ r w V s a b ψ i j)=
      c30rTod5DegenerateStationaryPhysicalMatrix (L*Γ) r (originalCountedBarrierScreenMatrix G)
        (c30rTod5DegenerateAngleSlots w) (c30rTod5DegenerateAngleSlots 0):=by
  intro L G
  have ident(i j:Ix4):originalExtremeSharpHorizonSlot g Γ r w V s a b ψ i j=
    actualNHDegenerateStaticTimeModel G (L*Γ) r w (originalLinearPhaseReading (eAxis i)) (originalLinearPhaseReading (eAxis j)):=by
    simp only [originalExtremeSharpHorizonSlot,G,L,actualExtremeSharpCanonicalAngularWeight,
     c30rTod5NativeSharpEndScreen,c30rTod5NativeEndRankCoefficient,mul_neg,sub_neg_eq_add]
  ext i j
  rw [ident]
  unfold actualNHDegenerateStaticTimeModel
  rw [write_the_genuine_comparison_screen_on_both_angular_columns]
  fin_cases i <;>fin_cases j <;>
    simp [originalLinearPhaseReading,chargedGaussianAngleProjection,axisRead,eAxis,originalCountedBarrierScreenMatrix,
      c30rTod5DegenerateStationaryPhysicalMatrix,c30rTod5DegenerateStationaryDiagonal,c30rTod5DegenerateStationaryShear,
      c30rTod5DegenerateAngleSlots,Matrix.mul_apply,Fin.sum_univ_four] <;>ring

/-- A signed or unsigned native angular label is left untouched: the physical
reference appearing in the sharp limit supplies all five arguments of the
model for every real time and every canonical parameter. -/
theorem the_same_genuine_charged_end_in_its_unchanged_receiving_chart_reads_exactly_its_canonical_curvature_barrier_model_at_every_time
 {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace A2 C]
 {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×C→M}
 (A:(i:C)→OriginalNativeChargedHorizonRoom H j i)(Γ:C→ℝ)(tr:C→ℝ×(ℝ×ℝ))(P:ℝ→C→C)(up:Bool)(i:C)(s:ℝ):
 let e:=chartAt A2 i
 let g:=fun y:A2=>originalChargedAngularGram (A i).A (chargedGaussianAngleInjection y)
 let V:=fun y:A2=> fderiv ℝ (fun q:ℝ×A2=>e (P (orientedStationaryTime up q.1) (e.symm q.2))) (0,y) (1,0)
 let w:=chargedNativePhysicalDriftVector (A i).A (Γ∘e.symm)
 let L:=fun y:A2=>let v:=tr (e.symm y);actualExtremeSharpCanonicalAngularWeight s (g y (V y) (V y)) v.1 v.2.1 v.2.2
 let G:=fun y:A2=>L y • c30rTod5NativeSharpEndScreen (g y) (V y) ((1-s)/(1+s))
 ∀z:E,let y:=chargedGaussianAngleProjection z
 originalSharpExtremePhysicalLimit A Γ tr P up i s z=
   c30rTod5DegenerateStationaryPhysicalMatrix (L y*Γ (e.symm y)) (axisRead 1 z) (originalCountedBarrierScreenMatrix (G y))
      (c30rTod5DegenerateAngleSlots (w y)) (c30rTod5DegenerateAngleSlots 0):=by
 intro e g V w L G z y
 exact the_exact_canonical_stationary_scaled_matrix_of_the_true_extreme_end_is_the_degenerate_graph_matrix_with_its_own_changed_screen_and_normal_factor
   (g y) (Γ (e.symm y)) (axisRead 1 z) (w y) (V y) s (tr (e.symm y)).1 (tr (e.symm y)).2.1 (tr (e.symm y)).2.2
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_genuine_charged_end_in_its_unchanged_receiving_chart_reads_exactly_its_canonical_curvature_barrier_model_at_every_time
