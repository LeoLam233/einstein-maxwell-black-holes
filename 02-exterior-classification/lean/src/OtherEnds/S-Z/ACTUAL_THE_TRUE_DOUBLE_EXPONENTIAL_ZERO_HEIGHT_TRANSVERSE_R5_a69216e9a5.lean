import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_TWO_STAGE_EXPONENTIAL_TUBE_IS_SMOOTH_IN_THE_TRUE_ORIGINAL_GENERATOR_TIME_BOTH_SCREEN_COORDINATES_AND_TRANSVERSE_HEIGHT_ON_EACH_PHYSICAL_FRAME_ORBIT_R4
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_SMOOTH_PHYSICAL_DOUBLE_SCREEN_TUBE_HAS_A_TRUE_LOCAL_INVERSE_ON_ITS_AXIS_FROM_ITS_NATIVE_FOUR_VECTOR_FRAME_R2
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_FIRST_SCREEN_DISK_AT_ZERO_HAS_EXACT_PHYSICAL_DERIVATIVES_EQUAL_TO_ITS_TWO_ORIGINAL_SCREEN_VECTORS_R5
import TOD6_OTHER_END_ACTUAL_THE_ORIGINAL_ZERO_DISPLACEMENT_RADIAL_TRANSPORT_FIXES_THE_GENERATOR_AND_THE_COMPLETE_ORIGINAL_PHYSICAL_PHASE
import TOD6_HORIZON_GENERATOR_ACTUAL_CANONICAL_PHYSICAL_TRANSVERSE_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1800000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.other_end_actual_zero_launch_transverse_of_the_true_marked_orbit_is_the_canonical_physical_observer_independent_vector
    (H:ClassificationInput (M:=M) (S:=S)) (γ:ℝ→M) (L W:(q:M)→TVec q) (E:Fin 2→ℝ→SpaceTimeModel) (s:ℝ) :
    H.originalMarkedOrbitTransverse γ L W E (0,s)=H.originalHorizonPhysicalTransverse (γ s) (L (γ s)) (E 0 s) (E 1 s) (W (γ s)) := by
  let D:=genuineScreenDiskLaunch (E 0 s) (E 1 s)
  let f:=fun w:ℝ×ℝ => H.originalMarkedOrbitDisk γ E w s
  have hD:=H.other_end_actual_linear_original_screen_exponential_at_zero_has_its_full_untwisted_physical_mfderivative (γ s) D
  have hk : H.originalMarkedOrbitRadial γ L E (0,s)=L (γ s):=by
    change (H.generatorActualTransportEnd ((γ s,D 0),L (γ s))).2=L (γ s)
    rw [D.map_zero,H.other_end_actual_original_zero_displacement_radial_transport_fixes_the_entire_true_frame]
  have hX:mfderiv 𝓘(ℝ,ℝ×ℝ) STModel f 0 (1,0)=E 0 s:=by
    have he:D (1,0)=E 0 s:=by change (1:ℝ) • E 0 s+(0:ℝ) • E 1 s=E 0 s;rw [one_smul,zero_smul,add_zero]
    exact (hD.2.2 (1,0)).trans he
  have hY:mfderiv 𝓘(ℝ,ℝ×ℝ) STModel f 0 (0,1)=E 1 s:=by
    have he:D (0,1)=E 1 s:=by change (0:ℝ) • E 0 s+(1:ℝ) • E 1 s=E 1 s;rw [zero_smul,one_smul,zero_add]
    exact (hD.2.2 (0,1)).trans he
  change H.originalHorizonPhysicalTransverse (f 0) (H.originalMarkedOrbitRadial γ L E (0,s)) (mfderiv 𝓘(ℝ,ℝ×ℝ) STModel f 0 (1,0)) (mfderiv 𝓘(ℝ,ℝ×ℝ) STModel f 0 (0,1)) (W (f 0))=_
  rw [hk,hX,hY,show f 0=γ s from hD.1]

/-- The original returned inverse still lands in spacetime; no separate
inverse, Jacobian, tame constant or choice of transverse is assumed. -/
theorem ClassificationInput.other_end_actual_canonical_physical_tube_of_the_real_ordinary_screen_has_its_own_local_inverse_at_each_original_generator_time
    (H:ClassificationInput (M:=M) (S:=S)) (γ:ℝ→M) (hγ:Continuous γ) (L W:(q:M)→TVec q) (E:Fin 2→ℝ→SpaceTimeModel)
    (s:ℝ) (hW:∀ y∈(extChartAt STModel (γ s)).target,ContDiffAt ℝ ∞ (writtenTime W (γ s)) y)
    (hS:LightScreen (H.g (γ s)) (L (γ s)) (E 0 s) (E 1 s)) (hk:H.g (γ s) (L (γ s)) (L (γ s))=0)
    (hPair:H.g (γ s) (L (γ s)) (W (γ s))≠0) (hF:H.g (γ s) (L (γ s)) (H.timeDirection (γ s))<0)
    (hJ:let p:=γ s
      ∀ t:ℝ,γ t∈(extChartAt STModel p).source →
      let Z:=writtenOriginalMarkedFrame γ L E p
      let G:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector (fun q:M => -(H.g q (W q))) p)
      HasDerivAt Z (G (Z t)) t ∧ ContDiffAt ℝ ∞ G (Z t)) :
    let x:OriginalGeneratorTubeParameters:=(s,(0,0))
    let N:=fun t:ℝ => fun b:ℝ×ℝ => H.originalMarkedOrbitTransverse γ L W E (b,t)
    ∃ e':OpenPartialHomeomorph OriginalGeneratorTubeParameters M,x∈e'.source ∧ EqOn e' (H.horizonOriginalActualPhysicalTube γ (E 0) (E 1) N) e'.source := by
  let p:=γ s
  let x:OriginalGeneratorTubeParameters:=(s,(0,0))
  let N:=fun t:ℝ => fun b:ℝ×ℝ => H.originalMarkedOrbitTransverse γ L W E (b,t)
  let G:=H.g p
  let lam:=fun q:M => -(H.g q (W q))
  have hGram:horizonScreenGramDet G (E 0 s) (E 1 s)≠0:=by
    change H.g p (E 0 s) (E 0 s)*H.g p (E 1 s) (E 1 s)-H.g p (E 0 s) (E 1 s)^2≠0
    have hh:=congrArg₂ (·-·) (congrArg₂ (·*·) hS.XX hS.YY) (congrArg (fun t:ℝ => t^2) hS.XY)
    exact hh.trans_ne (by norm_num)
  have hs: p∈(extChartAt STModel p).source:=mem_extChartAt_source _
  have hSlots:=H.original_horizon_physical_transverse_slots p (L p) (E 0 s) (E 1 s) (W p) hk hS.kX hS.kY hPair hGram hF
  have hN₀:N s 0=H.originalHorizonPhysicalTransverse p (L p) (E 0 s) (E 1 s) (W p):=
    H.other_end_actual_zero_launch_transverse_of_the_true_marked_orbit_is_the_canonical_physical_observer_independent_vector γ L W E s
  have hNZ:=H.other_end_actual_native_double_exponential_over_its_true_marked_orbit_is_smooth_in_generator_time_both_disk_variables_and_height γ hγ L W E p s hs hW hPair hGram hJ
  let Z:=writtenOriginalMarkedFrame γ L E p
  have hZ:ContDiffAt ℝ ∞ Z s:=H.other_end_actual_owned_real_generator_and_both_screen_slots_are_jointly_smooth_in_original_time_on_each_true_chart γ hγ L E lam p s hs hJ
  let U:=fun q:OriginalGeneratorTubeParameters => (q.2.1,q.1)
  have hU:ContDiffAt ℝ (1+1) U x:=contDiffAt_snd.fst.prodMk contDiffAt_fst
  have hNC:ContDiffAt ℝ (1+1) (fun q:OriginalGeneratorTubeParameters =>
      chartForward p (H.horizonOriginalCentralPhysicalDisk γ (E 0) (E 1) q.1 q.2.1) (N q.1 q.2.1)) x :=
    (hNZ.2.2.2.of_le (by simp)).comp (f:=U) x hU
  have h₁:H.g p (L p) (N s 0)=1:=by rw [hN₀];exact hSlots.1
  have h₂:H.g p (E 0 s) (N s 0)=0:=by rw [hN₀];exact hSlots.2.1
  have h₃:H.g p (E 1 s) (N s 0)=0:=by rw [hN₀];exact hSlots.2.2.1
  apply H.other_end_actual_true_original_two_launch_tube_has_an_inverse_at_each_genuine_smooth_null_frame γ (E 0) (E 1) N s (L p) hγ.continuousAt hS hk h₁ h₂ h₃
  · exact (hZ.fst.fst.of_le (by simp)).comp (f:=Prod.fst) x contDiffAt_fst
  · exact (hZ.snd.fst.of_le (by simp)).comp (f:=Prod.fst) x contDiffAt_fst
  · exact (hZ.snd.snd.of_le (by simp)).comp (f:=Prod.fst) x contDiffAt_fst
  · exact hNC
  · let F:=originalMarkedFrameField (coordTensor H.g p) (horizonFrameWrittenCovector lam p)
    let f:=ContinuousLinearMap.fst ℝ GeodesicState (SpaceTimeModel×SpaceTimeModel)
    let g:=ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel
    have hD:HasDerivAt Z (F (Z s)) s:=(hJ s hs).1
    have hV:HasDerivAt (fun t:ℝ => (extChartAt STModel p) (γ t)) (chartForward p p (L p)) s :=
      (g.comp f).hasFDerivAt.comp_hasDerivAt s hD
    exact hV.hasFDerivAt.comp x (ContinuousLinearMap.fst ℝ ℝ ((ℝ×ℝ)×ℝ)).hasFDerivAt

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_zero_launch_transverse_of_the_true_marked_orbit_is_the_canonical_physical_observer_independent_vector
#print axioms EMClassification.ClassificationInput.other_end_actual_canonical_physical_tube_of_the_real_ordinary_screen_has_its_own_local_inverse_at_each_original_generator_time
