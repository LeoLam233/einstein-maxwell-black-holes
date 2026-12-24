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


theorem original_native_finite_scalar_bounds_have_one_nonnegative_upper_bound {ι:Type*}[Fintype ι](f:ι→ℝ):
 ∃B≥0,∀i,f i≤B:=by
 classical
 refine ⟨∑i:ι,max 0 (f i),Finset.sum_nonneg (fun i _=>le_max_left _ _),?_⟩
 intro i
 exact (le_max_right 0 (f i)).trans (Finset.single_le_sum (f:=fun j:ι=>max 0 (f j)) (fun j _=>le_max_left _ _) (Finset.mem_univ i))

/-- No compactness is required in the time direction: the limiting
field is the actual smooth function of radius and angle. -/
theorem uniform_linear_zero_and_first_native_jet_errors_over_one_actual_compact_spatial_annulus_bound_all_true_times_and_all_four_directions_of_the_perturbed_scalar
 (π:E→L[ℝ]ℝ×Y)(U K:Set (ℝ×Y))(ku:K⊆U)(uo:IsOpen U)(kc:IsCompact K)
 (h:ℝ×Y→ℝ)(hc:ContDiffOn ℝ ∞ h U)(h₀:E→ℝ)(physical:∀z,π z∈U→h₀ z=h (π z))
 (f:ℝ→E→ℝ)(η:ℝ)(smooth:∀ε∈Ioo 0 η,∀z,π z∈U→DifferentiableAt ℝ (f ε) z)
 (rate:∀l:List Ix4,∃C≥0,∀ε∈Ioo 0 η,∀z,π z∈K→
    |gncActualOrdinaryWord l (fun w=>f ε w-h₀ w) z|≤C*ε):
 ∃B≥0,∀ε∈Ioo 0 (min η 1),∀z,π z∈K→|f ε z|≤B ∧ ∀i,|chartPartial (f ε) z i|≤B:=by
 classical
 obtain ⟨m,hm⟩:=(kc.image_of_continuousOn ((hc.continuousOn.mono ku).abs)).bddAbove
 have vals(q:ℝ×Y)(hq:q∈K):|h q|≤m:=hm (mem_image_of_mem _ hq)
 have norm(k:Ix4):∃β:ℝ,∀q∈K,|fderiv ℝ h q (π (eAxis k))|≤β:=by
   let F:=fun q:ℝ×Y=>fderiv ℝ h q (π (eAxis k))
   have sc:ContinuousOn F K:=by
     intro q hq
     have c:=hc.contDiffAt (uo.mem_nhds (ku hq))
     exact ((c.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).continuousAt.continuousWithinAt
   obtain ⟨b,hb⟩:=(kc.image_of_continuousOn sc.abs).bddAbove
   exact ⟨b,fun q hq=>hb (mem_image_of_mem _ hq)⟩
 choose mk mkBound using norm
 obtain ⟨m₁,mp₁,max₁⟩:=original_native_finite_scalar_bounds_have_one_nonnegative_upper_bound mk
 obtain ⟨d,dp,de⟩:=rate []
 choose dk dk₀ dkR using fun k:Ix4=>rate [k]
 obtain ⟨d₁,_,du⟩:=original_native_finite_scalar_bounds_have_one_nonnegative_upper_bound dk
 let b:=max 0 (max (m+d) (m₁+d₁))
 refine ⟨b,le_max_left _ _,?_⟩
 intro ε ep z hq
 have eη:ε∈Ioo 0 η:=⟨ep.1,ep.2.trans_le (min_le_left _ _)⟩
 have e₁:ε≤1:=ep.2.le.trans (min_le_right _ _)
 have compare (x y a d:ℝ)(ad:|x-y|≤d*ε)(bnd:|y|≤a)(pos:0≤d):|x|≤a+d:=by
    calc
     |x|=|(x-y)+y|:=by rw [sub_add_cancel]
     _≤|x-y|+|y|:=abs_add_le _ _
     _≤d*ε+a:=add_le_add ad bnd
     _≤a+d:=by linarith only [(mul_le_mul_of_nonneg_left e₁ pos).trans_eq (mul_one d)]
 have h0:h₀ z=h (π z):=physical z (ku hq)
 refine ⟨?_,?_⟩
 · have δ:|f ε z-h (π z)|≤d*ε:=by rw [←h0];exact de ε eη z hq
   exact ((compare _ _ _ _ δ (vals _ hq) dp).trans (le_max_left _ _)).trans (le_max_right _ _)
 · intro k
   have ref:h₀=ᶠ[𝓝 z] (h ∘ π):=by
     filter_upwards [(uo.preimage π.continuous).mem_nhds (ku hq)] with q hqc using physical q hqc
   have hd:=(hc.contDiffAt (uo.mem_nhds (ku hq))).differentiableAt (by simp)
   have hg:HasFDerivAt h₀ ((fderiv ℝ h (π z)).comp π) z:=
     (hd.hasFDerivAt.comp z π.hasFDerivAt).congr_of_eventuallyEq ref
   have diff:=((smooth ε eη z (ku hq)).hasFDerivAt.sub hg).fderiv
   have δ:|chartPartial (f ε) z k-fderiv ℝ h (π z) (π (eAxis k))|≤dk k*ε:=by
      have val:=dkR k ε eη z hq
      change |fderiv ℝ (f ε-h₀) z (eAxis k)|≤_ at val
      rw [diff] at val
      exact val
   exact ((compare _ _ _ _ δ (mkBound k _ hq) (dk₀ k)).trans (add_le_add (max₁ k) (du k)) |>.trans (le_max_right _ _)).trans (le_max_right _ _)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.uniform_linear_zero_and_first_native_jet_errors_over_one_actual_compact_spatial_annulus_bound_all_true_times_and_all_four_directions_of_the_perturbed_scalar
