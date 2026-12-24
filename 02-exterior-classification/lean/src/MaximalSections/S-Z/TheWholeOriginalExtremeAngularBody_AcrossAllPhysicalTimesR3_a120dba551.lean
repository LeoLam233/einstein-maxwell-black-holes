import C30RTod5TheSamePhysicalExtremeGaussianPaysItsTrueUniformAbsoluteInverseClockPriceAndFullPositiveSpatialApertureAtEverySmallRadiusR4
import C30RTod5TheSameDensityCorrectedClockPaysItsFutureSignAndRelativeTemporalApertureInOneOriginalPhysicalRoomR4
import C30RTod5TheOriginalCompactAngularBodyChoosesOneDepthAndOneSetOfNativeMetricPricesWithoutChangingAnyChartR5
import C30RTod5TheActualGaussianCoordinateVectorIsTheSameExponentiatedRadialVelocityAndCarriesTheOriginalTimeOrientationR4

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => (ℝ×ℝ)
local notation "X" => SpaceTimeModel
local notation "N₀" => C30RTod5GaussianChartModel
local notation "PC" => 𝓘(ℝ,E)

variable {M S:Type*}[TopologicalSpace M][ChartedSpace X M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

def C30RTod5PhysicalDensityClockGerm (H:ClassificationInput (M:=M) (S:=S))
    (τ ℓ:M→ℝ)(c k:ℝ)(p:M):Prop :=
  ContMDiffAt STModel RModel ∞ τ p ∧ ContMDiffAt STModel RModel ∞ ℓ p ∧
    (∀v:TVec p,FutureCausal H.g H.timeDirection p v→0<actualStationaryRealTangent (mfderiv STModel RModel τ p v)) ∧
    ∃ L:X≃L[ℝ]X,
      let T:=fderiv ℝ (actualGraphWriteOwnEndClock p L τ) 0
      let R:=fderiv ℝ (actualGraphWriteOwnEndClock p L ℓ) 0
      ball T (c*‖T‖)⊆H.actualGraphOwnScaledTemporalCone p L ∧ ‖R‖≤k*‖T‖

theorem c30rTod5_the_same_counted_extreme_stationary_writer_pays_both_uniform_smooth_future_and_matching_prices_of_its_own_density_corrected_time_and_depth
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet}(c:edgeComponents R.sectionSet)(up:Bool)(T:ℝ)(Tp:0<T)
    (D:PhysicalReferenceForOneOriginalMark R c)(ch:ChartedSpace E ↥c.val)
    (u:↥c.val→ℝ)(V:ℝ×↥c.val→M)(N:(w:ℝ×↥c.val)→TVec (V w))
    (model:ActualNativeCofinalNormalizedChargedGaussianModel R P c up T ch D.P u V N 0)
    (I:X≃L[ℝ]N₀):
    letI:=ch
    letI : IsManifold PC ∞ ↥c.val:=model.2.1
    let Q:=if up then H else H.horizonTimeReverse
    let j:=fun (r:ℝ)(w:ℝ×↥c.val)=>Q.actualExpBase (V w,r • N w)
    ∀(A:(i:↥c.val)→OriginalNativeChargedHorizonRoom H j i)(Γ:↥c.val→ℝ),
      ContMDiff PC RModel ∞ Γ→(∀y,0<Γ y)→OriginalRadiallyNormalizedMetricOfTheSameDegenerateHorizon A Γ→
      (∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i) ∧ originalHorizonDataDependOnTheSameActualAngularPlane (A i).A)→
      (∀i y,y∈ball (chartAt E i i) (A i).d→actualNativeHorizonWrittenBalance (A i).A (Γ∘(chartAt E i).symm) y= -1)→
    ∀ (τ ρ:M→ℝ)(w:ℝ),0<w→
      (∀r∈Ioo (0:ℝ) w,∀t y,ρ (j r (t,y))=r/Γ y ∧ τ (j r (t,y))=orientedStationaryTime up (t+Γ y/r))→
    ∃δ c₀ k:ℝ,0<δ ∧ 0<c₀ ∧ 0<k ∧
      ∀y:↥c.val,∀r∈Ioo (0:ℝ) δ,∀t:ℝ,
        C30RTod5PhysicalDensityClockGerm H τ (fun p=> -Real.log (ρ p)) c₀ k (j r (t,y)) := by
  classical
  letI : ChartedSpace E ↥c.val:=ch
  letI : IsManifold PC ∞ ↥c.val:=model.2.1
  intro Q j A Γ gs gp normalized owns bal τ ρ w wp native
  let C:=↥c.val
  letI : T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  letI : CompactSpace C := by
    obtain ⟨l,cl⟩:=c.property
    apply isCompact_iff_compactSpace.mp
    exact cl ▸ ((H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space
      R.sectionSet R.mixed).2.1 l).2.1
  let σ:=orientedStationaryTime up 1
  have σ₂:σ^2=1:=by cases up <;> norm_num [σ,orientedStationaryTime]
  have sg(v:ℝ):orientedStationaryTime up v=σ*v:=by cases up <;> simp [σ,orientedStationaryTime]
  let ℓ:=fun p:M=> -Real.log (ρ p)
  let U:=(1+‖I.toContinuousLinearMap‖)*(1+‖I.symm.toContinuousLinearMap‖)
  have Up:0<U:=by dsimp only [U];positivity
  obtain ⟨wr,wrp,radial⟩:=
    the_actual_transverse_null_velocity_is_past_for_the_same_normalized_Gaussian_material_writer_of_either_original_time_orientation_on_one_whole_positive_physical_collar R c up T D ch u V N 0 model
  let Price (a b k:ℝ)(y:C):Prop:=
    ∀r∈Ioo (0:ℝ) a,∀t:ℝ,C30RTod5PhysicalDensityClockGerm H τ ℓ b k (j r (t,y))
  have monotonePrice {a b k a' b' k':ℝ}(ar:a'≤a)(br:b'≤b)(kr:k≤k')(y:C)(yes:Price a b k y):Price a' b' k' y:=by
    intro r rr t
    obtain ⟨ts,ls,future,L,cone,ratio⟩:=yes r ⟨rr.1,rr.2.trans_le ar⟩ t
    refine ⟨ts,ls,future,L,?_,?_⟩
    · exact (ball_subset_ball (mul_le_mul_of_nonneg_right br (norm_nonneg _))).trans cone
    · exact ratio.trans (mul_le_mul_of_nonneg_right kr (norm_nonneg _))
  have around(i:C):∃δ b k:ℝ,0<δ ∧ 0<b ∧ 0≤k ∧
      ∃ O:Set C,IsOpen O ∧ i∈O ∧ ∀ y∈O,Price δ b k y:=by
    obtain ⟨d,dp,dA,δ,m,K,η,δp,mp,K0,ηp,actual⟩:=
      c30rTod5_the_same_charged_physical_end_pays_its_actual_negative_inverse_and_full_spatial_frame_on_every_small_density_clock_annulus_in_its_own_rooms
        R c up T Tp D ch u V N model A Γ gs gp normalized owns bal i σ σ₂
    let e:=chartAt E i
    let O:=e.source ∩ e ⁻¹' ball (e i) d
    have oo:IsOpen O:=e.isOpen_inter_preimage isOpen_ball
    have io:i∈O:=⟨mem_chart_source _ _,mem_ball_self dp⟩
    let width:=min δ (min w wr)
    have widthp:0<width:=lt_min δp (lt_min wp wrp)
    let b:=(1+3*K/m)⁻¹/U
    have bp:0<b:=by dsimp only [b];positivity
    refine ⟨width,b,U,widthp,bp,Up.le,O,oo,io,?_⟩
    intro y yo r rr t
    let a:=e y
    have aK:a∈closedBall (e i) d:=ball_subset_closedBall yo.2
    let z:=originalChargedNativePhaseVector (t,r,a)
    let Y:=originalChargedGaussianAngularWriter j i
    let g:=Γ∘e.symm
    let W:=chargedNativePhysicalDriftVector (A i).A g a
    have ar : c30rTod5WriteActualNativeGaussianPhase z=(t,r,a):=
      c30rTod5_the_actual_native_charged_phase_vector_has_the_literal_original_gaussian_read t r a
    have rz:axisRead 1 z=r:=congrArg (fun z:N₀=>z.2.1) ar
    have az:(axisRead 2 z,axisRead 3 z)=a:=congrArg (fun z:N₀=>z.2.2) ar
    have kr:actualSingleNullCollarRead z=(r,t,a):=Prod.ext rz (Prod.ext (congrArg (fun z:N₀=>z.1) ar) az)
    have YY:Y z=j r (t,y):=by
      change j (actualSingleNullCollarRead z).1
        ((actualSingleNullCollarRead z).2.1,e.symm (actualSingleNullCollarRead z).2.2)=_
      rw [kr,show e.symm a=y from e.left_inv yo.1]
    obtain ⟨inside,diff,reg,x1,det,invBound,invNeg,Bnd,gap⟩:=
      actual a aK r ⟨rr.1,rr.2.trans_le (min_le_left _ _)⟩ t
    have rad:=radial r ⟨rr.1,rr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩ (t,y)
    have signed:FutureCausal H.g H.timeDirection (Y z) (mfderiv STModel STModel Y z (-σ • eAxis 1)):=by
      have j:=c30rTod5_in_the_literal_gaussian_room_the_same_exponential_null_velocity_orients_the_original_radial_leg
        H up j e.symm z (reg.1.mdifferentiableAt (by simp))
      apply j <;> rw [kr, show e.symm a=y from e.left_inv yo.1]
      · exact rad.2.1
      · exact rad.2.2
    have rrw:axisRead 1 z∈Ioo (0:ℝ) w:=by
      rw [rz];exact ⟨rr.1,rr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    have band:∀ᶠ q:X in 𝓝 z,axisRead 1 q∈Ioo (0:ℝ) w:=
      ((axisRead 1).continuous.tendsto z).eventually (isOpen_Ioo.mem_nhds rrw)
    have rt:(c30rTod5RawPhysicalDensityTime g σ ∘ c30rTod5WriteActualNativeGaussianPhase)=ᶠ[𝓝 z](τ∘Y):=by
      filter_upwards [band] with q hq
      have h:=(native (axisRead 1 q) hq (axisRead 0 q) (e.symm (axisRead 2 q,axisRead 3 q))).2
      rw [sg] at h
      exact h.symm
    have rl:(c30rTod5RawPhysicalDensityDepth g ∘ c30rTod5WriteActualNativeGaussianPhase)=ᶠ[𝓝 z](ℓ∘Y):=by
      filter_upwards [band] with q hq
      have h:=(native (axisRead 1 q) hq (axisRead 0 q) (e.symm (axisRead 2 q,axisRead 3 q))).1
      change Real.log (g (axisRead 2 q,axisRead 3 q))-Real.log (axisRead 1 q)= -Real.log (ρ (Y q))
      change ρ (Y q)=axisRead 1 q/g (axisRead 2 q,axisRead 3 q) at h
      have qpos:0<g (axisRead 2 q,axisRead 3 q):=gp _
      rw [h,Real.log_div hq.1.ne' qpos.ne']
      ring
    have paid:=c30rTod5_the_actual_density_clock_feeds_both_relative_matching_estimates_in_its_own_original_spacetime_room
      H I Y z τ ℓ g σ σ₂ W (az.symm ▸ gp (e.symm a)) (rz.symm ▸ rr.1)
      (az.symm ▸ diff) reg rt rl det signed m K mp K0
    have hx:axisRead 1 z/g (axisRead 2 z,axisRead 3 z)≤1:=by rw [rz,az];exact x1
    have hneg:c30rTod5ActualClockDualSquare (restMassActualNativeSpacetimeTensorPull Y H.g z)
      (c30rTod5PhysicalDensityClockCovector (g (axisRead 2 z,axisRead 3 z)) (axisRead 1 z)
        (fderiv ℝ g (axisRead 2 z,axisRead 3 z) (1,0)) (fderiv ℝ g (axisRead 2 z,axisRead 3 z) (0,1)))<0:=by
      rw [rz,az];exact invNeg
    simp only [rz,az] at paid
    have result:=paid x1 invNeg Bnd gap
    change C30RTod5PhysicalDensityClockGerm H τ ℓ b U (Y z) at result
    exact YY ▸ result
  obtain ⟨δ,b,k,δp,bp,k0,all⟩:=
    c30rTod5_a_single_late_physical_radius_and_spatial_lower_bound_fit_every_true_angular_chart Price
      (@monotonePrice) around
  exact ⟨δ,b,k+1,δp,bp,by positivity,fun y=>monotonePrice le_rfl le_rfl (le_add_of_nonneg_right zero_le_one) y (all y)⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_counted_extreme_stationary_writer_pays_both_uniform_smooth_future_and_matching_prices_of_its_own_density_corrected_time_and_depth
