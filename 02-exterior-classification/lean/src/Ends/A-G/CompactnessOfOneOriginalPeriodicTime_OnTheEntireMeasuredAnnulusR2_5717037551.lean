import C30RSeatEndsTheSameOriginalExtremeEndHasEveryScaledSpacetimeJetOfItsThreeLiteralRatioNormalizedADMPotentialsAtItsOwnCompactAnnulusWithItsRealCorotatingClockAndMaterialAngleR4
import C30RSeatEndsTheActualRescaledAnnulusSharesItsCompactSlabJetRatesWithEveryTrueTimeOnTheSameSpatialAnnulusBecauseThePhysicalPeriodShrinksToZeroR2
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


private theorem scalarOriginalFiniteClockReconstruction (z:E):
 originalChargedNativePhaseVector (axisRead 0 z,axisRead 1 z,chargedGaussianAngleProjection z)=z:=by
 ext i;fin_cases i <;>simp [originalChargedNativePhaseVector,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
private theorem scalarOriginalCompactFundamentalClockSlice (T:ℝ)(K:Set (ℝ×Y))(kc:IsCompact K):
 IsCompact {z∈{q:E|(axisRead 1 q,chargedGaussianAngleProjection q)∈K}|axisRead 0 z∈Icc (0:ℝ) T}:=by
 let F:=originalChargedNativePhaseVector
 have fc:Continuous F:=by unfold F originalChargedNativePhaseVector;fun_prop
 have eq:F '' (Icc (0:ℝ) T×ˢK)={z∈{q:E|(axisRead 1 q,chargedGaussianAngleProjection q)∈K}|axisRead 0 z∈Icc (0:ℝ) T}:=by
  ext z;constructor
  · rintro ⟨p,⟨ht,hk⟩,rfl⟩
    have r:axisRead 1 (F p)=p.2.1:=by simp [F,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
    have t:axisRead 0 (F p)=p.1:=by simp [F,originalChargedNativePhaseVector,chargedGaussianAngleInjection,axisRead,eAxis]
    have y:chargedGaussianAngleProjection (F p)=p.2.2:=by ext <;>simp [F,originalChargedNativePhaseVector,chargedGaussianAngleInjection,chargedGaussianAngleProjection,axisRead,eAxis]
    exact ⟨by change (axisRead 1 (F p),chargedGaussianAngleProjection (F p))∈K;rw [r,y];exact hk, t.symm ▸ ht⟩
  · rintro ⟨hz,ht⟩
    exact ⟨(axisRead 0 z,axisRead 1 z,chargedGaussianAngleProjection z),⟨ht,hz⟩,scalarOriginalFiniteClockReconstruction z⟩
 rw [←eq];exact (isCompact_Icc.prod kc).image fc

/-- For a scalar field slot no regularity of its limiting function is
needed. A single positive physical scale already bounds that limit on the
whole time line, by its actual period and a compact spatial annulus. -/
theorem the_real_positive_time_period_of_one_reference_scale_and_the_genuine_all_time_zero_order_error_yield_a_uniform_absolute_bound_on_each_original_field_slot_on_the_whole_spatial_annulus
 (U:Set E)(K:Set (ℝ×Y))(kc:IsCompact K)
 (S:Set E)(trueS:S={z:E|(axisRead 1 z,chargedGaussianAngleProjection z)∈K})(su:S⊆U)
 (η T:ℝ)(hp:0<η)(tp:0<T)(f:ℝ→E→ℝ)(h:E→ℝ)(C:ℝ)(C₀:0≤C)
 (cont:∀ε∈Ioo (0:ℝ) η,ContinuousOn (f ε) U)
 (period:∀ε∈Ioo (0:ℝ) η,∀z∈U,f ε (z+(ε*T) • eAxis 0)=f ε z)
 (cost:∀ε∈Ioo (0:ℝ) η,∀z∈S,|f ε z-h z|≤C*ε):
 ∃B≥0,∀ε∈Ioo (0:ℝ) (min η 1),∀z∈S,|f ε z|≤B:=by
 let ε₀:=min η 1/2
 have ep:ε₀∈Ioo (0:ℝ) η:=⟨half_pos (lt_min hp zero_lt_one),(half_lt_self (lt_min hp zero_lt_one)).trans_le (min_le_left _ _)⟩
 have e1:ε₀≤1:=(half_le_self (le_min hp.le zero_le_one)).trans (min_le_right _ _)
 let V:={z∈S|axisRead 0 z∈Icc (0:ℝ) (ε₀*T)}
 have vc:IsCompact V:=by dsimp only [V];rw [trueS];exact scalarOriginalCompactFundamentalClockSlice _ K kc
 obtain ⟨m,hm⟩:=(vc.image_of_continuousOn (((cont ε₀ ep).mono (fun _ hz=>su hz.1)).abs)).bddAbove
 have stable:∀z∈S,∀s:ℝ,z+s • eAxis 0∈S:=by
   intro z hz s
   rw [trueS] at hz ⊢
   change (axisRead 1 (z+s • eAxis 0),chargedGaussianAngleProjection (z+s • eAxis 0))∈K
   have q:chargedGaussianAngleProjection (z+s • eAxis 0)=chargedGaussianAngleProjection z:=by ext <;>simp [chargedGaussianAngleProjection,axisRead,eAxis]
   rw [q];simpa [axisRead,eAxis] using hz
 refine ⟨max 0 (m+2*C),le_max_left _ _,?_⟩
 intro ε he z hz
 obtain ⟨w,hw,wt,_,fw⟩:=gnc_actual_same_period_fundamental_representative S (f ε₀) (ε₀*T) (mul_pos ep.1 tp) stable (fun q hq=>period ε₀ ep q (su hq)) z hz
 have zero:|f ε₀ z|≤m:=by rw [←fw];exact hm (mem_image_of_mem _ (show w∈V from ⟨hw,wt⟩))
 have q₀:=cost ε₀ ep z hz
 have qε:=cost ε ⟨he.1,he.2.trans_le (min_le_left _ _)⟩ z hz
 have diff:|f ε z|≤|f ε z-h z|+|h z-f ε₀ z|+|f ε₀ z|:=by
   calc
    _=|(f ε z-h z)+(h z-f ε₀ z)+f ε₀ z|:=by congr 1;ring
    _≤_ := (abs_add_le ((f ε z-h z)+(h z-f ε₀ z)) (f ε₀ z)).trans (add_le_add (abs_add_le (f ε z-h z) (h z-f ε₀ z)) (le_refl |f ε₀ z|))
 rw [abs_sub_comm (h z)] at diff
 apply le_trans _ (le_max_right _ _)
 linarith only [diff,qε,q₀,zero,(mul_le_mul_of_nonneg_left e1 C₀).trans_eq (mul_one C),
   (mul_le_mul_of_nonneg_left (he.2.le.trans (min_le_right _ _)) C₀).trans_eq (mul_one C)]
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_real_positive_time_period_of_one_reference_scale_and_the_genuine_all_time_zero_order_error_yield_a_uniform_absolute_bound_on_each_original_field_slot_on_the_whole_spatial_annulus
