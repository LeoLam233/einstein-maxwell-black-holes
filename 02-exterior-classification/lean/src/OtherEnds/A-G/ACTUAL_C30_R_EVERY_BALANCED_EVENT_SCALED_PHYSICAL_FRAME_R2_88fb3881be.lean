import TOD6_OTHER_END_ACTUAL_C30R_THE_TRUE_ACTUAL_BALANCED_CORNER_NORMAL_COORDINATES_HAVE_A_UNIFORM_DUAL_FUTURE_CONE_APERTURE_FOR_THEIR_LOGARITHMIC_TIME_AND_A_CONTROLLED_RADIAL_COVECTOR_IN_THE_SAME_PHYSICAL_COFRAME_R3
import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_STATIONARY_TRANSPORT_OF_A_TRUE_BALANCED_PHYSICAL_COFRAME_PRESERVES_ITS_ENTIRE_DUAL_FUTURE_CONE_AND_THE_EXACT_TWO_COVECTORS_OF_THE_RADIAL_AND_TIME_READERS_AT_EVERY_REAL_TIME_R3
import TOD6_OTHER_END_ACTUAL_C30R_THE_SAME_BALANCED_PHYSICAL_END_FRAME_AND_TWO_READERS_REBASE_INTO_THE_ORIGINAL_SCALED_MATCHING_CHART_WITH_A_UNIFORM_MODEL_CONDITION_NUMBER_INDEPENDENT_OF_RADIUS_AND_STATIONARY_TIME_R3
import GEODESIC_ACTUAL_STATIONARY_ACCELERATION_R4
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open Tod4
/-- One aperture and one radial constant for the entire compact reference
and *all* real stationary translates. The two clocks at the translated event
are the original pulled-back physical readers. The receiving L is constructed
rather than prescribed separately for each inequality. -/
theorem ClassificationInput.all_stationary_translates_of_the_same_balanced_original_normal_room_supply_the_two_native_scaled_prices_of_one_actual_matching_clock
    (H:ClassificationInput (M:=M) (S:=S)) {X Y:Type*}[TopologicalSpace X]
    [NormedAddCommGroup Y][NormedSpace ℝ Y][FiniteDimensional ℝ Y]
    (K:Set X)(kc:IsCompact K)(κ:ℝ)(kp:0<κ)(I:SpaceTimeModel≃L[ℝ](ℝ×ℝ×Y))
    (F:X→(ℝ×ℝ×Y)→M)(A B:M→ℝ):
    let E:=ℝ×ℝ×Y;let j:=fun x:X=>F x 0
    let da:=ContinuousLinearMap.fst ℝ ℝ (ℝ×Y)
    let db:E→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ Y).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×Y))
    let D: (x:X)→E→L[ℝ]TVec (j x):=fun x=>mfderiv 𝓘(ℝ,E) STModel (F x) 0
    let g:=fun w:X×E=>H.g (j w.1) (D w.1 w.2) (D w.1 w.2)
    let dir:=fun w:X×E=>H.g (j w.1) (D w.1 w.2) (H.timeDirection (j w.1))
    let t:=fun m:M=>(Real.log (A m)-Real.log (B m))/(2*κ)
    let rad:=fun m:M=> -(Real.log (A m)+Real.log (B m))/2
    Continuous g→Continuous dir→
    (∀x∈K,Injective (D x) ∧
      let k:=D x (1,(0,0));let n:=D x (0,(1,0))
      H.g (j x) k k=0∧H.g (j x) n n=0∧0<H.g (j x) k n∧
       FutureCausal H.g H.timeDirection (j x) k∧FutureCausal H.g H.timeDirection (j x) (-n)∧
       ∀y:Y,H.g (j x) (D x (0,(0,y))) k=0∧H.g (j x) (D x (0,(0,y))) n=0)→
    ∃U:Set X,IsOpen U∧K⊆U∧∃c>0,∃C>0,∀x∈U,∀r:ℝ,0<r→A (j x)=r→B (j x)=r→
      HasFDerivAt (A∘F x) da 0→HasFDerivAt (B∘F x) db 0→MDifferentiableAt 𝓘(ℝ,E) STModel (F x) 0→
      Bijective (D x)→MDifferentiableAt STModel RModel A (j x)→MDifferentiableAt STModel RModel B (j x)→
      ∀s:ℝ,let p:=H.flow.eval s (j x)
        let t':=fun m:M=>t (H.flow.eval (-s) m)+s
        let rad':=rad∘H.flow.eval (-s)
        ∃L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
          (∀v,L v=chartForward p p (H.framePush s (j x) (D x (I v))))∧
          let T:=fderiv ℝ (actualGraphWriteOwnEndClock p L t') 0
          let R:=fderiv ℝ (actualGraphWriteOwnEndClock p L rad') 0
          Metric.ball T (c*‖T‖)⊆H.actualGraphOwnScaledTemporalCone p L∧‖R‖≤C*‖T‖:=by
  classical
  intro E j da db D g dir t rad gc fc ez
  obtain ⟨U,uo,uk,c,cp,C,Cp,all⟩:=
    H.the_actual_two_logarithmic_readers_in_a_normal_corner_frame_have_a_uniform_physical_future_covector_aperture_and_a_bounded_logarithmic_radius_ratio_near_the_entire_compact_balanced_face K kc κ kp F A B gc fc ez
  let V:=1+‖I.toContinuousLinearMap‖
  let W:=1+‖I.symm.toContinuousLinearMap‖
  have vP:0<V:=by dsimp [V];positivity
  have wP:0<W:=by dsimp [W];positivity
  refine ⟨U,uo,uk,c/(V*W),div_pos cp (mul_pos vP wP),C*(V*W),mul_pos Cp (mul_pos vP wP),?_⟩
  intro x xu r rp ar br ad bd fs bij am bm s p t' rad'
  let G:=H.flow.eval s ∘ F x
  have rev:H.flow.eval (-s) p=j x:=by change H.flow.eval (-s) (H.flow.eval s (j x))=_;rw [←H.flow.add,neg_add_cancel,H.flow.zero]
  have la : MDifferentiableAt RModel RModel Real.log (A (j x)) :=
    mdifferentiableAt_iff_differentiableAt.mpr (Real.differentiableAt_log (ar.trans_ne rp.ne'))
  have lb : MDifferentiableAt RModel RModel Real.log (B (j x)) :=
    mdifferentiableAt_iff_differentiableAt.mpr (Real.differentiableAt_log (br.trans_ne rp.ne'))
  have logA : MDifferentiableAt STModel RModel (Real.log ∘ A) (j x) := la.comp (j x) am
  have logB : MDifferentiableAt STModel RModel (Real.log ∘ B) (j x) := lb.comp (j x) bm
  have dt : MDifferentiableAt STModel RModel t (j x) := by
    have dc : MDifferentiableAt STModel RModel (fun _ : M => (2*κ)⁻¹) (j x) := mdifferentiableAt_const
    have eq : t = fun m => (2*κ)⁻¹ * ((Real.log ∘ A) m - (Real.log ∘ B) m) :=
      funext fun _ => div_eq_inv_mul _ _
    rw [eq]
    exact dc.mul (logA.sub logB)
  have dr : MDifferentiableAt STModel RModel rad (j x) := by
    have dc : MDifferentiableAt STModel RModel (fun _ : M => (2:ℝ)⁻¹) (j x) := mdifferentiableAt_const
    have eq : rad = fun m => (2:ℝ)⁻¹ * (-((Real.log ∘ A) m + (Real.log ∘ B) m)) :=
      funext fun _ => div_eq_inv_mul _ _
    rw [eq]
    exact dc.mul (logA.add logB).neg
  have phi:MDifferentiableAt STModel STModel (H.flow.eval s) (j x):=(H.metric_stationary s).1.contMDiffAt.mdifferentiableAt (by simp)
  have back:MDifferentiableAt STModel STModel (H.flow.eval (-s)) p:=(H.metric_stationary (-s)).1.contMDiffAt.mdifferentiableAt (by simp)
  have gf:MDifferentiableAt 𝓘(ℝ,E) STModel G 0:=phi.comp 0 fs
  have dtBack : MDifferentiableAt STModel RModel t (H.flow.eval (-s) p) := by rw [rev]; exact dt
  have drBack : MDifferentiableAt STModel RModel rad (H.flow.eval (-s) p) := by rw [rev]; exact dr
  have gt : MDifferentiableAt STModel RModel t' p := (dtBack.comp p back).add mdifferentiableAt_const
  have gr : MDifferentiableAt STModel RModel rad' p := drBack.comp p back
  have td:DifferentiableAt ℝ (t∘F x) 0:=mdifferentiableAt_iff_differentiableAt.mp (dt.comp 0 fs)
  obtain ⟨_,_,_,jet,_,_,_,trans⟩:=H.the_actual_stationary_transport_of_the_balanced_physical_frame_keeps_the_whole_original_future_covector_cone_and_the_written_log_time_and_radius_at_arbitrary_translation (F x) fs t rad td s
  have pay:=(trans c C).mpr (all x xu r rp ar br ad bd)
  have jd:Bijective (mfderiv 𝓘(ℝ,E) STModel G 0):=by
    have same:(mfderiv 𝓘(ℝ,E) STModel G 0:E→SpaceTimeModel)=H.framePush s (j x) ∘ D x:=funext jet
    change Bijective (mfderiv 𝓘(ℝ,E) STModel G 0:E→SpaceTimeModel)
    rw [same]
    exact (H.framePush_bijective s (j x)).comp bij
  obtain ⟨L,cols,_,_,_,_,cone,ratio⟩:=H.the_physical_balanced_end_frame_generates_its_own_scaled_native_chart_and_the_uniform_dual_clock_aperture_and_radial_ratio_used_in_the_actual_global_time_matching I G gf t' rad' gt gr c C cp Cp jd pay.1 pay.2
  exact ⟨L,fun v=>(cols v).trans (congrArg (chartForward p p) (jet (I v))),cone,ratio⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.all_stationary_translates_of_the_same_balanced_original_normal_room_supply_the_two_native_scaled_prices_of_one_actual_matching_clock
