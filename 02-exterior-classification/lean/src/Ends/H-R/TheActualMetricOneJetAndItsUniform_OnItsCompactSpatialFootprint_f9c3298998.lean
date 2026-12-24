import C30RSeatEndsEveryActualCorotatingOneJetWithItsUniformLinearDifferenceFromASmoothSpatialLimitIsUniformlyBoundedAtEveryRealTimeOverTheOriginalCompactPositiveRatioBodyR2
import C30RSeatEndsAStrictNegativeDeterminantOnOneCompactFamilyOfRealLimitingMetricsGivesOneActualUniformOpenFourSlotMarginForAllItsSmallPhysicalPerturbationsR4
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic Tod3.Recovery Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators Matrix Manifold
open EMClassification.Tod3.SpinObstruction.C30RSeatSpin
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "RC" => (ModelWithCorners.prod RModel PC)
local notation "RRC" => (ModelWithCorners.prod RModel RC)
local notation "V₃" => (ℝ×(ℝ×ℝ))
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]


theorem the_true_all_time_metric_and_its_original_native_one_jet_share_a_uniform_determinant_gap_and_entry_bound_against_one_smooth_spatial_limit
 (π:E→L[ℝ]ℝ×Y)(U K:Set (ℝ×Y))(ku:K⊆U)(uo:IsOpen U)(kc:IsCompact K)
 (h:ℝ×Y→FourMatrix)(hc:∀i j,ContDiffOn ℝ ∞ (fun q=>h q i j) U)(hn:∀q∈K,(h q).det<0)
 (h₀:E→FourMatrix)(physical:∀z,π z∈U→h₀ z=h (π z))
 (G:ℝ→E→FourMatrix)(η:ℝ)(ep:0<η)
 (smooth:∀ε∈Ioo 0 η,∀i j,∀z,π z∈U→DifferentiableAt ℝ (fun w=>G ε w i j) z)
 (rate:∀i j,∀l:List Ix4,∃C≥0,∀ε∈Ioo 0 η,∀z,π z∈K→
    |gncActualOrdinaryWord l (fun w=>G ε w i j-h₀ w i j) z|≤C*ε):
 ∃δ>0,δ≤η ∧ ∃ν>0,∃B≥0,∀ε∈Ioo (0:ℝ) δ,∀z,π z∈K→
 (G ε z).det≤ -ν ∧ ∀i j,|G ε z i j|≤B ∧ ∀k,|chartPartial (fun q=>G ε q i j) z k|≤B:=by
 classical
 have cont:ContinuousOn h K:=continuousOn_pi.mpr fun i=>continuousOn_pi.mpr fun j=>((hc i j).continuousOn).mono ku
 obtain ⟨ν,np,near⟩:=one_compact_true_angular_family_of_negative_determinant_matrices_has_a_single_positive_margin_both_for_the_entries_and_for_the_perturbed_physical_determinant K kc h cont hn
 have bound (p:Ix4×Ix4):∃b≥0,∀ε∈Ioo (0:ℝ) (min η 1),∀z,π z∈K→|G ε z p.1 p.2|≤b ∧ ∀k,|chartPartial (fun q=>G ε q p.1 p.2) z k|≤b:=
   uniform_linear_zero_and_first_native_jet_errors_over_one_actual_compact_spatial_annulus_bound_all_true_times_and_all_four_directions_of_the_perturbed_scalar π U K ku uo kc _ (hc p.1 p.2) _
    (fun z hz=>congrFun (congrFun (physical z hz) p.1) p.2) _ η (fun ε he=>smooth ε he p.1 p.2) (rate p.1 p.2)
 choose b bp bounds using bound
 obtain ⟨B,Bp,Bb⟩:=original_native_finite_scalar_bounds_have_one_nonnegative_upper_bound b
 have zer(p:Ix4×Ix4):∃d≥0,∀ε∈Ioo (0:ℝ) η,∀z,π z∈K→|G ε z p.1 p.2-h₀ z p.1 p.2|≤d*ε:=rate p.1 p.2 []
 choose d dp cmp using zer
 obtain ⟨C,Cp,Cd⟩:=original_native_finite_scalar_bounds_have_one_nonnegative_upper_bound d
 let δ:=min (min η 1) (ν/(C+1))
 have den:0<C+1:=by linarith
 have dη:δ≤η:=(min_le_left _ _).trans (min_le_left η 1)
 refine ⟨δ,lt_min (lt_min ep zero_lt_one) (div_pos np den),dη,ν,np,B,Bp,?_⟩
 intro ε he z hz
 have hh:ε∈Ioo (0:ℝ) (min η 1):=⟨he.1,he.2.trans_le (min_le_left _ _)⟩
 refine ⟨near _ hz _ (fun i j=>?_ ),?_⟩
 · rw [←physical z (ku hz)]
   have dq:=cmp (i,j) ε ⟨he.1,he.2.trans_le dη⟩ z hz
   have ce:ε*(C+1)≤ν:=(le_div_iff₀ den).mp (he.2.le.trans (min_le_right _ _))
   calc _≤d (i,j)*ε:=dq
        _≤C*ε:=mul_le_mul_of_nonneg_right (Cd _) he.1.le
        _≤ν:=by nlinarith only [ce,he.1.le]
 · intro i j
   have q:=bounds (i,j) ε hh z hz
   exact ⟨q.1.trans (Bb _),fun k=>(q.2 k).trans (Bb _)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_all_time_metric_and_its_original_native_one_jet_share_a_uniform_determinant_gap_and_entry_bound_against_one_smooth_spatial_limit
