import C30RSeatEndsTheLogarithmOfTheActualShiftedAffinePhaseHasOriginalGeodesicNonaffinityKappaAndItsSignedGaussianRoomHasRadialLongitudinalSlopeMinusTwoKappaR3
import C30RSeatEndsActualSmoothSignedGaussianChart
import C30RSeatEndsSignedMaterialDirection

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C][IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ C]

def ActualRegularLogGaussianPrice (H:ClassificationInput (M:=M) (S:=S))(V:ℝ×C→M)(J:ℝ→ℝ×C→M)(κ t:ℝ)(y:C):Prop:=
  let E:=ℝ×(ℝ×(ℝ×ℝ));let u:=chartAt (ℝ×ℝ) y
  let x:E:=(0,(t,u y));let Z:=fun z:E=>(z.2.1,u.symm z.2.2);let p:=V (Z x)
  let J₀:=fun b:E=>J b.1 (Z b);let j:=fun b:E=>extChartAt STModel p (J₀ b)
  let G:=coordTensor H.g p;let clock:E:=(0,1,0);let radial:E:=(1,0)
  (∃(A:OpenPartialHomeomorph E SpaceTimeModel)(O:Set E),IsOpen O ∧ x∈O ∧ O⊆A.source ∧ EqOn j A O ∧
     ∀z∈O,J₀ z∈(extChartAt STModel p).source ∧ ContMDiffAt 𝓘(ℝ,E) STModel ∞ J₀ z ∧
       ContDiffAt ℝ ∞ j z ∧ ContDiffAt ℝ ∞ A.symm (j z) ∧
       (∃L:E≃L[ℝ]SpaceTimeModel,HasFDerivAt j (L:E→L[ℝ]SpaceTimeModel) z) ∧
       ∀v:E,immersionMetric G j z v radial=v.2.1) ∧
    immersionA G j x clock=κ • fderiv ℝ j x clock ∧
    immersionDM G j x radial clock clock= -2*κ

/-- No prescribed surface-gravity scalar on a different putative chart:
the normal is selected by THIS sheet, its true zero-radius axis is the
original affine phase at K=e^(κt−w)−A, and the radial price is read in
the very same four-dimensional chart whose open inverse is exhibited.
The orientation reversal Q may change the time field, not the metric. -/
theorem every_actual_signed_exponential_room_of_the_physical_logarithmic_half_has_full_spacetime_inverse_and_its_own_radial_longitudinal_metric_slope
    (H Q:ClassificationInput (M:=M) (S:=S))(same:Q.g=H.g)
    (V:ℝ×C→M)(γ:C→(ℝ×ℝ)→L[ℝ](ℝ×ℝ)→L[ℝ]ℝ)(N:(v:ℝ×C)→TVec (V v))
    (L:C→M×SpaceTimeModel)(κ:ℝ)(w A:C→ℝ):
    let I:=𝓘(ℝ,ℝ×ℝ);let Z:=RModel.prod I;let D:=fun v=>mfderiv Z STModel V v
    let K:=fun v:ℝ×C=>Real.exp (κ*v.1-w v.2)-A v.2
    let J:=fun (r:ℝ)(v:ℝ×C)=>Q.actualExpBase (V v,r • N v)
    (∀v,V v=(H.originalCenteredAffinePhase (L v.2) (K v)).1)→
    (∀v,K v∈H.originalCenteredAffineDomain (L v.2))→
    ContMDiff Z STModel ∞ V→(∀v,Injective (D v))→
    (∀v,∀a b:ℝ×(ℝ×ℝ),Q.g (V v) (D v a) (D v b)=γ v.2 a.2 b.2)→
    (∀y v,v≠0→0<γ y v v)→(∀v,Q.g (V v) (D v (1,0)) (Q.timeDirection (V v))<0)→
    (∀v,Q.g (V v) (D v (1,0)) (N v)=1 ∧ (∀a:ℝ×ℝ,Q.g (V v) (D v (0,a)) (N v)=0) ∧ Q.g (V v) (N v) (N v)=0)→
    ∀t y,ActualRegularLogGaussianPrice H V J κ t y:=by
  classical
  intro I Z D K J read domain vs rank gram pos future n t y
  let E:=ℝ×(ℝ×(ℝ×ℝ));let u:=chartAt (ℝ×ℝ) y
  let x:E:=(0,(t,u y));let angular:=u.symm (u y)
  let Z₀:=fun z:E=>(z.2.1,u.symm z.2.2);let p:=V (Z₀ x)
  let J₀:=fun b:E=>J b.1 (Z₀ b);let j:=fun b:E=>extChartAt STModel p (J₀ b)
  let G:=coordTensor H.g p;let clock:E:=(0,1,0);let radial:E:=(1,0)
  let c:=H.originalCenteredAffinePhase (L angular)
  let f:=fun s:ℝ=>Real.exp (κ*s-w angular)-A angular
  obtain ⟨A₀,O,op,inside,sub,eq,smooth⟩:=each_native_material_angle_and_physical_time_level_has_one_true_two_sided_smooth_open_signed_exponential_chart_with_its_exact_radial_metric_row_on_every_point Q V γ N t y vs rank gram pos future n
  have reg(z:E)(hz:z∈O):J₀ z∈(extChartAt STModel p).source ∧
      ContMDiffAt 𝓘(ℝ,E) STModel ∞ J₀ z ∧ ContDiffAt ℝ ∞ j z ∧ ContDiffAt ℝ ∞ A₀.symm (j z) ∧
      (∃B:E≃L[ℝ]SpaceTimeModel,HasFDerivAt j (B:E→L[ℝ]SpaceTimeModel) z) ∧
      ∀v:E,immersionMetric G j z v radial=v.2.1:=by
    obtain ⟨s,m,a,b,l,r⟩:=smooth z hz
    refine ⟨s,m,a,b,l,?_⟩
    intro l
    have h:=r l
    change immersionMetric (coordTensor Q.g p) j z l radial=l.2.1 at h
    rwa [same] at h
  refine ⟨⟨A₀,O,op,inside,sub,eq,reg⟩,?_⟩
  have zeroJ(v:ℝ×C):J 0 v=V v:=by
    change Q.actualExpBase (V v,(0:ℝ) • N v)=V v;rw [zero_smul]
    exact congrArg Prod.fst (Q.actualExpPhase_zero_launch (V v))
  have axis(s:ℝ):j (x+s • clock)=(phaseIn p (c (f (t+s)))).1:=by
    have z:x+s • clock=((0:ℝ),(t+s,u y)):=by
      apply Prod.ext
      · change (0:ℝ)+s*0=0;ring
      · apply Prod.ext
        · change t+s*1=t+s;ring
        · change u y+s • (0:ℝ×ℝ)=u y;simp
    rw [z]
    change extChartAt STModel p (J 0 (t+s,angular))=_
    rw [zeroJ,read];rfl
  have physic(s:ℝ):H.GeoAt c (f (t+s)):=
    (H.the_original_maximal_centered_affine_geodesic_is_one_real_physical_phase_on_its_open_signed_parameter_interval_and_restricts_to_every_finite_true_geodesic_patch_with_that_initial_event_and_velocity (L angular)).2.2.2.2 _ (domain (t+s,angular))
  have near:∀ᶠ s:ℝ in 𝓝 0,(c (f (t+s))).1∈(extChartAt STModel p).source:=by
    let b:=fun s:ℝ=>V (t+s,angular)
    have cb:Continuous b:=vs.continuous.comp ((continuous_const.add continuous_id).prodMk continuous_const)
    have zero:b 0=p:=by dsimp [b,p,Z₀,x,angular];rw [add_zero]
    have nb:=cb.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source (I:=STModel) p).mem_nhds (show b 0∈(extChartAt STModel p).source from zero.symm ▸ mem_extChartAt_source p))
    filter_upwards [nb] with s hs
    have hz:=read (t+s,angular)
    change V (t+s,angular)∈(extChartAt STModel p).source at hs
    rwa [hz] at hs
  have ds:∀ᶠ a in 𝓝 x,ContDiffAt ℝ ∞ j a:=by
    filter_upwards [op.mem_nhds inside] with z hz;exact (reg _ hz).2.2.1
  have pair:∀ᶠ a in 𝓝 x,immersionMetric G j a clock radial=1:=by
    filter_upwards [op.mem_nhds inside] with z hz;exact (reg _ hz).2.2.2.2.2 clock
  exact the_original_smooth_Gaussian_room_through_a_true_logarithmically_parameterized_affine_horizon_has_longitudinal_radial_slope_minus_twice_the_same_kappa H c p κ (A angular) (w angular) t j x clock radial axis
    (near.mono (fun s h=>⟨physic s,h⟩)) ds pair

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_actual_signed_exponential_room_of_the_physical_logarithmic_half_has_full_spacetime_inverse_and_its_own_radial_longitudinal_metric_slope
