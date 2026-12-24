import C30RTod5TheActualUnmodifiedMixedBandIsTimelikeInItsCorotatingTravelPhaseOnTheSameRealPositiveWedgeR3

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap Matrix C30RSeatEnds Metric
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M] [TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}

/-- On the true unchanged mixed band, the genuine stationary flight
canceled by its own physical angular transport is timelike uniformly
at all sufficiently deep radii in a fixed compact angular room.
This bound is chosen before the clipped or unclipped finite
radial coordinate of any compact filling is selected. -/
theorem c30rTod5_the_actual_mixed_corotating_original_band_has_its_true_timelike_velocity_on_one_uniform_depth_before_cutting
    {C Y:Type*}[TopologicalSpace C][TopologicalSpace Y](mark:C≃ₜY)
    (G:Ω×Y→M)(κ η:ℝ)(kp:0<κ)(hp:0<η)(P:StationaryFlow C)
    (flight:∀r∈Ioo (0:ℝ) η,∀t y,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
      H.flow.eval t (G ((r,r),mark y))=
        G ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (P.eval t y)))
    (B:∀i:Y,OriginalCountedPhysicalRindlerPatch H G κ i)(k:Y)
    (E₀:Set Y)(EC:IsCompact E₀)(Em:E₀⊆(B k).near)
    (dθ:∀q∈E₀,DifferentiableAt ℝ ((B q).θ∘(B k).θ.symm:Ω→Ω) ((B k).θ q))
    (pos:∀q∈E₀,∀u:Ω,u≠0 → 0<c30rTod5GenuineMixedLimitingAngularGram (B k).g ((B k).θ q) u u):
    ∃d>0,d≤η ∧ ∀y:C,mark y∈E₀ → ∀r∈Ioo (0:ℝ) d,
      let c(t:ℝ):M:=H.flow.eval t (G ((r,r),mark (P.eval (-t) y)))
      MDifferentiableAt RModel STModel c 0 ∧ H.g (c 0) (velocity c 0) (velocity c 0)<0 :=by
  obtain ⟨_,_,near⟩:=
    c30rTod5_the_same_mixed_end_supplies_the_uniform_full_gram_price_for_its_native_rindler_cap_on_every_compact_subroom
      H G κ kp B k E₀ EC Em dθ pos
  obtain ⟨w,wp,_,wd⟩:=near (κ^2/2) (half_pos (sq_pos_of_pos kp))
  refine ⟨min w η,lt_min wp hp,min_le_right _ _,?_⟩
  intro y hy r rp
  have W:r∈Ioo (0:ℝ) w:=⟨rp.1,rp.2.trans_le (min_le_left _ _)⟩
  have Q:r∈Ioo (0:ℝ) η:=⟨rp.1,rp.2.trans_le (min_le_right _ _)⟩
  obtain ⟨pO,_,err⟩:=wd (mark y) hy r W (0:ℝ)
  let t:=c30rTod5CanonicalTravelSlots.symm (r,r,(B k).θ (mark y))
  have tt:t=c30rTod5GenuineMixedAngularInjection ((B k).θ (mark y)) + r • (eAxis 0+eAxis 1):=by
    apply PiLp.ext;intro j
    fin_cases j <;> simp [t,c30rTod5CanonicalTravelSlots,c30rTod5GenuineMixedAngularInjection,eAxis] <;> rfl
  let raw:=c30rTod5MixedNativeTravelGram κ (restMassActualNativeSpacetimeTensorPull (B k).X H.g) t
  let limit:=c30rTod5NormalizedMixedRindlerFourMatrix κ
    (c30rTod5GenuineMixedLimitingAngularGram (B k).g ((B k).θ (mark y)))
  have U:dist raw limit<κ^2/2:=by
    have z: H.flow.eval (0:ℝ)∘(B k).X=(B k).X:=by funext x;exact H.flow.zero ((B k).X x)
    simpa only [z,raw,limit,tt] using err
  have ee:|raw 0 0-limit 0 0|<κ^2/2:=by
    have b:=((Matrix.norm_le_iff (norm_nonneg (raw-limit))).mp le_rfl (0:Ix4) (0:Ix4))
    rw [dist_eq_norm] at U
    rw [←Real.norm_eq_abs]
    exact b.trans_lt U
  have done:raw 0 0<0:=by
    have a:(limit : C30RTod5AnnulusTensor) 0 0= -κ^2:=rfl
    rw [a] at ee
    have h:=lt_of_le_of_lt (le_abs_self (raw 0 0-(-κ^2))) ee
    nlinarith only [h,sq_pos_of_pos kp]
  have ttO:t∈(B k).O:=by rw [tt];exact pO
  exact c30rTod5_the_real_unmodified_mixed_strip_has_its_physical_time_one_direction_from_the_same_corotating_normal_flight
    mark G κ η P flight k (B k) r Q y ((B k).use (Em hy)) ttO done
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_mixed_corotating_original_band_has_its_true_timelike_velocity_on_one_uniform_depth_before_cutting
