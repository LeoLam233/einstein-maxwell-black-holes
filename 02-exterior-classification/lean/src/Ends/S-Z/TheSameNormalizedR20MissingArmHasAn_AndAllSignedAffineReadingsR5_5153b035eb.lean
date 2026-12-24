import C30RSeatEndsTheGenuineLogarithmicArmAtAnyAttainedAffineFixedPointHasAnActualSmoothSignedSpacetimeAxisFromItsOwnPositiveSamplesAndCanonicalRayAloneR4
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

theorem the_original_canonical_spacetime_exponential_from_one_genuine_signed_sample_of_a_maximal_ray_recovers_every_other_actually_attained_sample_in_both_directions
    (H:ClassificationInput (M:=M) (S:=S))(L:M×SpaceTimeModel){a b:ℝ}
    (ha:a∈H.originalCenteredAffineDomain L)(hb:b∈H.originalCenteredAffineDomain L):
    let c:=H.originalCenteredAffinePhase L
    H.actualExpBase ((c a).1,(b-a) • (c a).2)=(c b).1:=by
  intro c
  let h:=b-a
  obtain ⟨_,conv,_,_,geo⟩:=H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity L
  have mem(t:ℝ)(ht:t∈Icc (0:ℝ) 1):h*t+a∈H.originalCenteredAffineDomain L:=by
    rcases le_total a b with f|r
    · apply conv a ha b hb
      have t₁:0≤h*t:=mul_nonneg (sub_nonneg.mpr f) ht.1
      have t₂:h*t≤h*1:=mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr f)
      dsimp [h] at t₁ t₂ ⊢;constructor <;> linarith
    · apply conv b hb a ha
      have t₁:h*t≤0:=mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr r) ht.1
      have t₂:h*1≤h*t:=mul_le_mul_of_nonpos_left ht.2 (sub_nonpos.mpr r)
      dsimp [h] at t₁ t₂ ⊢;constructor <;> linarith
  let f:=fun v:ℝ=>c (v+a)
  have fl:H.Flight 1 (phaseScale h (c a)) (phaseScale h (c b)):=by
    refine ⟨zero_le_one,fun u:ℝ=>phaseScale h (f (h*u)),?_,?_,?_⟩
    · simp [f]
    · simp [f,h]
    · intro t ht
      have hd:H.GeoAt f (h*t):=(geo _ (mem t ht)).shift
      exact hd.affine_scale
  have flightEq := H.actualExpPhase_eq_of_true_flight fl
  have point := congrArg (fun q : M × SpaceTimeModel => q.1) flightEq
  exact point

variable {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]
local notation "Ω" => (ℝ×ℝ)
local notation "IΩ" => 𝓘(ℝ,Ω)

/-- This theorem takes the actual gauge, L, B, logarithmic clock and
angle atlas CHOSEN ONCE by the producer of the physical arm. In
particular, it may be applied UNDER its existentials, without a second
choice of observation fields for its material overlaps. No angular
dependence of a separately supplied normalization ratio is assumed. -/
theorem in_the_actual_R20_ordinary_half_the_signed_physical_axis_of_its_completed_chart_is_the_same_original_affine_ray_at_every_attained_parameter_and_returns_to_the_genuine_separated_origin
    [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
    {k:edgeOf R.sectionSet→Bool×(M×SpaceTimeModel)}(marks:H.IntrinsicMixedFiniteSectionMark (edgeOf R.sectionSet) k)
    (label:C→edgeOf R.sectionSet)(up:Bool)(L:C→M×SpaceTimeModel)(B:ℝ→C→ℝ×ℝ)
    (w:C→ℝ)(T a:ℝ)(tp:0<T)(ap:1<a)
    (gauged:∀y:C,∃u:ℝ,0<u ∧ L y=phaseScale u (k (label y)).2)
    (returned:∀y:C,ActualAffineRead H (L y) (H.stationaryPhase (orientedStationaryTime up T) (L y)) (B T y) ∧ (B T y).2=a⁻¹)
    (domain:∀v:ℝ×C,Real.exp ((Real.log a/T)*v.1-w v.2)-(B T v.2).1/(a-1)∈H.originalCenteredAffineDomain (L v.2))
    (smooth:ContMDiff (RModel.prod IΩ) STModel ∞
      (fun v:ℝ×C=>(H.originalCenteredAffinePhase (L v.2) (Real.exp ((Real.log a/T)*v.1-w v.2)-(B T v.2).1/(a-1))).1))
    (y:C)(ord:(label y).val.point∉H.HplusClosed∩H.HminusClosed)(side:(k (label y)).1=up)
    (m:H.originalPhysicalSeparatedDoubleSurface)
    (own:H.OriginalSignedCutRayOrigin (k (label y)).1 (k (label y)).2 m.val)
    (fix:H.originalDoubleKillingLabel T m=m):
    let e:=chartAt Ω y;let b:=e y
    let A₀:=fun z:C=>(B T z).1/(a-1)
    let ρ:=fun (A:ℝ)(z:C)=>Real.exp (-w z)*A-A₀ z
    let c:=fun (A:ℝ)(z:C)=>phaseScale (Real.exp (-w z)) (H.originalCenteredAffinePhase (L z) (ρ A z))
    ∃s:ℝ,0<s ∧ let F:=fun z:ℝ×Ω=>H.actualExpBase ((c s (e.symm z.2)).1,(z.1-s) • (c s (e.symm z.2)).2)
      ∃U:Set (ℝ×Ω),IsOpen U ∧ ((0:ℝ),b)∈U ∧
        F (0,b)=m.val.point ∧ (∀z∈U,ContMDiffAt 𝓘(ℝ,ℝ×Ω) STModel ∞ F z) ∧
        (∀z:ℝ×Ω,ρ z.1 (e.symm z.2)∈H.originalCenteredAffineDomain (L (e.symm z.2))→
             F z=(c z.1 (e.symm z.2)).1) ∧
        (∀z:ℝ×Ω,0<z.1→F z=(c z.1 (e.symm z.2)).1) ∧
        (∀ᶠ t:ℝ in 𝓝 0,F (t,b)=(c t y).1) ∧
        HasDerivAt (fun t:ℝ=>extChartAt STModel m.val.point (F (t,b)))
          (chartForward m.val.point (c 0 y).1 (c 0 y).2) 0 ∧ (c 0 y).2≠0:=by
  classical
  intro e b A₀ ρ c
  let κ:=Real.log a/T
  have kp:0<κ:=div_pos (Real.log_pos ap) tp
  have gr:=H.the_actual_Killing_action_on_the_original_separated_bifurcation_surface_itself_is_jointly_continuous_has_the_exact_group_law_and_projects_to_the_same_original_spacetime_flow
  have back:H.originalDoubleKillingLabel (-T) m=m:=by
    have eq:=gr.2.2.1 T (-T) m
    rw [neg_add_cancel,gr.2.1,fix] at eq;exact eq.symm
  have oriented:H.actualSeparatedStationaryHomeomorph (orientedStationaryTime (k (label y)).1 T) m.val=m.val:=by
    cases h:(k (label y)).1
    · exact congrArg Subtype.val back
    · exact congrArg Subtype.val fix
  obtain ⟨u,ut,fit⟩:=gauged y
  have rt:ActualAffineRead H (phaseScale u (k (label y)).2) (H.stationaryPhase (orientedStationaryTime (k (label y)).1 T) (phaseScale u (k (label y)).2)) (B T y):=by
    rw [←fit,side];exact (returned y).1
  obtain ⟨mark,r,d,a₁,_,dp,gain,inc,values,_,fixed,_,at0,event,_,_⟩:=
    the_ordinary_R20_matched_origin_and_every_true_positive_observer_normalization_put_the_whole_completed_axis_on_the_same_original_affine_ray_up_to_one_constant_positive_scale R marks (label y) ord m.val own T tp oriented u (w y) ut (B T y) rt
  have aa:a₁=a:=inv_inj.mp ((congrArg Prod.snd values).symm.trans (returned y).2)
  subst a₁
  have zeroD:-A₀ y∈H.originalCenteredAffineDomain (L y):=by rwa [fit]
  have event₀:(H.originalCenteredAffinePhase (L y) (-A₀ y)).1=m.val.point:=by rwa [fit]
  have trueD(z:C)(t:ℝ)(ht:0<t):ρ t z∈H.originalCenteredAffineDomain (L z):=by
    have eq:Real.exp (κ*(Real.log t/κ)-w z)=Real.exp (-w z)*t:=by
      rw [show κ*(Real.log t/κ)=Real.log t by field_simp [kp.ne'],sub_eq_add_neg,Real.exp_add,Real.exp_log ht,mul_comm]
    change Real.exp (-w z)*t-A₀ z∈_
    rw [←eq];exact domain (Real.log t/κ,z)
  have inChart:(e.symm b)=y:=e.left_inv (mem_chart_source Ω y)
  have ownSmooth(v:ℝ):∀ᶠ z:ℝ×Ω in 𝓝 (v,b),ContMDiffAt 𝓘(ℝ,ℝ×Ω) STModel ∞
      (fun q:ℝ×Ω=>(H.originalCenteredAffinePhase (L (e.symm q.2))
         (Real.exp (κ*q.1-w (e.symm q.2))-A₀ (e.symm q.2))).1) z:=by
    have trg:b∈e.target:=e.map_source (mem_chart_source Ω y)
    filter_upwards [(e.open_target.preimage (continuous_snd:Continuous (@Prod.snd ℝ Ω))).mem_nhds (show (v,b)∈Prod.snd ⁻¹' e.target from trg)] with z inside
    have right:ContMDiffAt IΩ IΩ ∞ e.symm z.2:=(contMDiffOn_chart_symm (I:=IΩ) (x:=y)).contMDiffAt (e.open_target.mem_nhds inside)
    have snd':ContMDiffAt 𝓘(ℝ,ℝ×Ω) IΩ ∞ Prod.snd z:=contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
    have fst':ContMDiffAt 𝓘(ℝ,ℝ×Ω) RModel ∞ Prod.fst z:=contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
    exact (smooth _).comp z (fst'.prodMk (right.comp z snd'))
  obtain ⟨s,sp,U,ou,ub,sm,_,ef,_⟩:=a_genuine_logarithmic_horizon_arm_of_the_same_old_spacetime_has_a_smooth_signed_physical_axis_at_every_actual_material_overlap_without_an_assumed_axis_gluing_map H (fun ζ=>L (e.symm ζ)) (fun ζ=>w (e.symm ζ)) (fun ζ=>A₀ (e.symm ζ)) κ kp b
    (fun ζ t hp=>trueD _ t hp) (by rwa [inChart]) ownSmooth
  let F:=fun z:ℝ×Ω=>H.actualExpBase ((c s (e.symm z.2)).1,(z.1-s) • (c s (e.symm z.2)).2)
  have hExact(z:ℝ×Ω)(hz:ρ z.1 (e.symm z.2)∈H.originalCenteredAffineDomain (L (e.symm z.2))):F z=(c z.1 (e.symm z.2)).1:=by
    let q:=e.symm z.2
    have sample:=the_original_canonical_spacetime_exponential_from_one_genuine_signed_sample_of_a_maximal_ray_recovers_every_other_actually_attained_sample_in_both_directions H (L q) (trueD q s sp) hz
    have δ:(z.1-s)*Real.exp (-w q)=ρ z.1 q-ρ s q:=by dsimp [ρ];ring
    change H.actualExpBase ((H.originalCenteredAffinePhase (L q) (ρ s q)).1,(z.1-s) • (Real.exp (-w q) • (H.originalCenteredAffinePhase (L q) (ρ s q)).2))=(H.originalCenteredAffinePhase (L q) (ρ z.1 q)).1
    rw [smul_smul,δ];exact sample
  have F₀:F (0,b)=m.val.point:=by
    rw [show F (0,b)=(c 0 (e.symm b)).1 from hExact _ (by simpa [ρ,inChart] using zeroD),inChart]
    simpa [c,ρ,phaseScale] using event₀
  obtain ⟨openD,_,_,_,geo⟩:=H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity (L y)
  have cont:Continuous (fun t:ℝ=>ρ t y):=continuous_const.mul continuous_id |>.sub continuous_const
  have owned:∀ᶠ t:ℝ in 𝓝 0,ρ t y∈H.originalCenteredAffineDomain (L y):=
    cont.continuousAt.preimage_mem_nhds (openD.mem_nhds (by simpa [ρ] using zeroD))
  have same:∀ᶠ t:ℝ in 𝓝 0,F (t,b)=(c t y).1:=by
    filter_upwards [owned] with t ht
    simpa only [inChart] using hExact (t,b) (by simpa only [inChart] using ht)
  let d₀:=Real.exp (-w y);let r₀:=A₀ y
  have h:H.GeoAt (H.originalCenteredAffinePhase (L y)) (d₀*0+ -r₀):=geo _ (by simpa [d₀,r₀] using zeroD)
  have h':H.GeoAt (fun t=>(H.originalCenteredAffinePhase (L y)) (t+ -r₀)) (d₀*0):=h.shift
  have real:H.GeoAt (fun t=>c t y) 0:=by
    simpa only [c,ρ,d₀,r₀,sub_eq_add_neg] using
      (h'.affine_scale:H.GeoAt (fun t=>phaseScale d₀ ((H.originalCenteredAffinePhase (L y)) (d₀*t+ -r₀))) 0)
  have c₀:(c 0 y).1=m.val.point:=by simpa [c,ρ,phaseScale] using event₀
  have grad:HasDerivAt (fun t=>extChartAt STModel m.val.point ((c t y).1)) (chartForward m.val.point (c 0 y).1 (c 0 y).2) 0:=
    (real.read m.val.point (c₀.symm ▸ mem_extChartAt_source m.val.point)).fst
  let Z:=mark.phase (k (label y)).1
  have nz:Z.2≠0:=(mark.foot (k (label y)).1).its_outgoing_clock_column_is_the_nonzero_true_null_initial_velocity_and_its_short_positive_ray_lies_on_the_original_selected_closed_side.2.2.1
  have ev:H.originalCenteredAffinePhase (L y) (-A₀ y)=phaseScale d⁻¹ Z:=by
    rw [fit];change H.originalCenteredAffinePhase _ (-((B T y).1/(a-1)))=_
    rw [fixed,←neg_mul];exact (actual_read_reverses inc).2.2
  have vel:(c 0 y).2=Real.exp (-w y) • (d⁻¹ • Z.2):=by
    change Real.exp (-w y) • (H.originalCenteredAffinePhase (L y) (Real.exp (-w y)*0-A₀ y)).2=_
    rw [mul_zero,zero_sub,ev];rfl
  have vn:(c 0 y).2≠0:=by rw [vel];exact smul_ne_zero (Real.exp_pos _).ne' (smul_ne_zero (inv_ne_zero dp.ne') nz)
  exact ⟨s,sp,U,ou,ub,F₀,fun z h=>(sm z h).2,hExact,fun z hp=>hExact z (trueD _ _ hp),same,
    grad.congr_of_eventuallyEq (same.mono (fun t ht=>congrArg (extChartAt STModel m.val.point) ht)),vn⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.in_the_actual_R20_ordinary_half_the_signed_physical_axis_of_its_completed_chart_is_the_same_original_affine_ray_at_every_attained_parameter_and_returns_to_the_genuine_separated_origin
