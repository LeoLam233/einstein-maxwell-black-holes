import TOD6_OTHER_END_ACTUAL_IN_EVERY_GENUINE_NORMALIZED_ORDINARY_HORIZON_ROOM_THE_FULL_ORIGINAL_PHYSICAL_METRIC_OF_ITS_ACTUAL_SWEEP_IS_THE_METRIC_OF_THE_SAME_ZERO_TIME_SCREEN_AFTER_DISCARDING_BOTH_NATIVE_TIME_COMPONENTS_R3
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

theorem OriginalNormalizedSmoothNullLeafRoom.the_original_physical_metric_of_any_smooth_map_tangent_to_the_true_ordinary_sheet_is_exactly_the_pullback_of_its_actual_angular_metric_through_the_same_native_reader
    {H:ClassificationInput (M:=M) (S:=S)}{p:M}(A:OriginalNormalizedSmoothNullLeafRoom H p)(ord:p∈H.Hplus)
    {X:Type*}[TopologicalSpace X][ChartedSpace (ℝ×ℝ) X]:
    let Y:=ℝ×ℝ;let I:=𝓘(ℝ,Y)
    ∀ᶠ m in 𝓝 p,∀(f:X→M)(x:X),f x=m→MDifferentiableAt I STModel f x→
      (∀ᶠ y in 𝓝 x,f y∈H.HplusClosed)→∀u v:TangentSpace I x,
      H.g (f x) (mfderiv I STModel f x u) (mfderiv I STModel f x v)=
         A.actualNativeAngleMetric (A.read (f x)).2.1
           (mfderiv I I (fun y=>(A.read (f y)).2.1) x u) (mfderiv I I (fun y=>(A.read (f y)).2.1) x v):=by
  intro Y I
  let E:=ℝ×Y;let K:=𝓘(ℝ,E)
  let L:=fun b:OriginalGeneratorTubeParameters=>(b.1,b.2.1)
  let R:=L∘A.read
  let J:=A.actualTimeAngleSweep
  have ls:ContDiff ℝ ∞ L:=contDiff_fst.prodMk contDiff_snd.fst
  have R0:R p=0:=congrArg L A.read_center
  have rt:Tendsto R (𝓝 p) (𝓝 0):=R0 ▸ ls.continuous.continuousAt.comp (A.smooth_read.self_of_nhds.continuousAt)
  have atR:=rt.eventually (A.the_sweep_of_this_specific_normalized_ordinary_room_reads_its_same_physical_angular_metric_at_every_nearby_clock_and_annihilates_arbitrary_clock_components_in_both_slots ord)
  have nr:Tendsto A.read (𝓝 p) (𝓝 0):=A.read_center ▸ A.smooth_read.self_of_nhds.continuousAt.tendsto
  have undo:∀ᶠ m in 𝓝 p,m∈H.HplusClosed→J (R m)=m:=by
    filter_upwards [A.event_inverse,nr.eventually A.native_face] with m back face hm
    have e:(A.read m).2.2=0:=face.2.1.mp (back.symm ▸ hm)
    have eq:((A.read m).1,((A.read m).2.1,(0:ℝ)))=A.read m:=Prod.ext rfl (Prod.ext rfl e.symm)
    exact (congrArg A.toPhysical eq).trans back
  filter_upwards [atR,A.smooth_read,eventually_eventually_nhds.mpr undo] with m pay read near
  intro f x fx df sheet u v
  subst m
  let k:=R∘f
  have dk:MDifferentiableAt I K k x:=((contMDiffAt_iff_contDiffAt.mpr ls.contDiffAt).comp (f x) read).mdifferentiableAt (by simp) |>.comp x df
  have eq:f=ᶠ[𝓝 x](J∘k):=by
    filter_upwards [df.continuousAt.tendsto.eventually near,sheet] with z h s
    exact (h s).symm
  have der:=eq.mfderiv_eq (I:=I) (I':=STModel)
  rw [mfderiv_comp x (pay.1.mdifferentiableAt (by simp)) dk] at der
  let π:E→L[ℝ]Y:=ContinuousLinearMap.snd ℝ ℝ Y
  have dπ:mfderiv K I π (k x)=π:=by rw [mfderiv_eq_fderiv];exact π.hasFDerivAt.fderiv
  have piD:MDifferentiableAt K I π (k x):=mdifferentiableAt_iff_differentiableAt.mpr π.differentiableAt
  have ar(w:TangentSpace I x):mfderiv I I (fun y=>(A.read (f y)).2.1) x w=(mfderiv I K k x w).2:=by
    change mfderiv I I (π∘k) x w=_
    rw [mfderiv_comp x piD dk,dπ];rfl
  have d(w:TangentSpace I x):mfderiv I STModel f x w=mfderiv K STModel J (k x) (mfderiv I K k x w):=congrArg (fun B:(Y→L[ℝ]SpaceTimeModel)=>B w) der
  have point:f x=J (k x):=eq.self_of_nhds
  rw [ar u,ar v,d u,d v]
  calc
    H.g (f x) _ _=H.g (J (k x)) (mfderiv K STModel J (k x) (mfderiv I K k x u)) (mfderiv K STModel J (k x) (mfderiv I K k x v)):=congrArg (fun m=>H.g m (mfderiv K STModel J (k x) (mfderiv I K k x u)) (mfderiv K STModel J (k x) (mfderiv I K k x v))) point
    _= _:=pay.2 _ _
end
end EMClassification
#print axioms EMClassification.OriginalNormalizedSmoothNullLeafRoom.the_original_physical_metric_of_any_smooth_map_tangent_to_the_true_ordinary_sheet_is_exactly_the_pullback_of_its_actual_angular_metric_through_the_same_native_reader
