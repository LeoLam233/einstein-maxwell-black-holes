import TOD6_OTHER_END_ACTUAL_C30R_TWO_TRUE_ORDINARY_SHEET_MAPS_WITH_MATCHING_ANGLE_GERMS_HAVE_THE_SAME_ORIGINAL_METRIC_PULLBACK_WHILE_THEIR_NATIVE_CLOCKS_MAY_DIFFER_R2
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
/-- Same native two-angle material reader; source dimension is not tied
to the angular dimension, permitting a full three-dimensional recut. -/
private theorem physical_ordinary_angle_form_pulls_back_the_metric_on_a_source_of_any_native_model
    {H:ClassificationInput (M:=M) (S:=S)}{p:M}(A:OriginalNormalizedSmoothNullLeafRoom H p)(ord:p∈H.Hplus)
    {E₀ Y₀ X:Type*}[NormedAddCommGroup E₀][NormedSpace ℝ E₀][TopologicalSpace Y₀][TopologicalSpace X][ChartedSpace Y₀ X](I₀:ModelWithCorners ℝ E₀ Y₀):
    let Y:=ℝ×ℝ;let I:=𝓘(ℝ,Y)
    ∀ᶠ m in 𝓝 p,∀(f:X→M)(x:X),f x=m→MDifferentiableAt I₀ STModel f x→
      (∀ᶠ y in 𝓝 x,f y∈H.HplusClosed)→∀u v:TangentSpace I₀ x,
      H.g (f x) (mfderiv I₀ STModel f x u) (mfderiv I₀ STModel f x v)=
         A.actualNativeAngleMetric (A.read (f x)).2.1
           (mfderiv I₀ I (fun y=>(A.read (f y)).2.1) x u) (mfderiv I₀ I (fun y=>(A.read (f y)).2.1) x v):=by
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
  have dk:MDifferentiableAt I₀ K k x:=((contMDiffAt_iff_contDiffAt.mpr ls.contDiffAt).comp (f x) read).mdifferentiableAt (by simp) |>.comp x df
  have eq:f=ᶠ[𝓝 x](J∘k):=by
    filter_upwards [df.continuousAt.tendsto.eventually near,sheet] with z h s
    exact (h s).symm
  have der:=eq.mfderiv_eq (I:=I₀) (I':=STModel)
  rw [mfderiv_comp x (pay.1.mdifferentiableAt (by simp)) dk] at der
  let π:E→L[ℝ]Y:=ContinuousLinearMap.snd ℝ ℝ Y
  have dπ:mfderiv K I π (k x)=π:=by rw [mfderiv_eq_fderiv];exact π.hasFDerivAt.fderiv
  have piD:MDifferentiableAt K I π (k x):=mdifferentiableAt_iff_differentiableAt.mpr π.differentiableAt
  have ar(w:TangentSpace I₀ x):mfderiv I₀ I (fun y=>(A.read (f y)).2.1) x w=(mfderiv I₀ K k x w).2:=by
    change mfderiv I₀ I (π∘k) x w=_
    rw [mfderiv_comp x piD dk,dπ];rfl
  have d(w:TangentSpace I₀ x):mfderiv I₀ STModel f x w=mfderiv K STModel J (k x) (mfderiv I₀ K k x w):=congrArg (fun B:(E₀→L[ℝ]SpaceTimeModel)=>B w) der
  have point:f x=J (k x):=eq.self_of_nhds
  rw [ar u,ar v,d u,d v]
  calc
    H.g (f x) _ _=H.g (J (k x)) (mfderiv K STModel J (k x) (mfderiv I₀ K k x u)) (mfderiv K STModel J (k x) (mfderiv I₀ K k x v)):=congrArg (fun m=>H.g m (mfderiv K STModel J (k x) (mfderiv I₀ K k x u)) (mfderiv K STModel J (k x) (mfderiv I₀ K k x v))) point
    _= _:=pay.2 _ _


/-- Sliding a written section to a different (even angularly varying)
time on the SAME family of physical null generators never changes the
pullback tensor. Work in one true ordinary angular room at a time;
each localValue time comparison is made along the true spacetime null path.
Continuation uses connectedness of the real recutting parameter, not
compactness of the space of angles. -/
theorem any_continuous_deformation_of_native_time_cuts_along_the_same_actual_null_clocks_leaves_their_full_physical_pullback_metric_unchanged
    {X E Y W:Type*}[TopologicalSpace X][NormedAddCommGroup E][NormedSpace ℝ E][TopologicalSpace Y]
    [TopologicalSpace W][ChartedSpace Y W](I:ModelWithCorners ℝ E Y)
    (H:ClassificationInput (M:=M) (S:=S))(V:ℝ×X→M)(vc:Continuous V)
    (vr:∀z,V z∈H.Hplus)
    (null:∀t x,MDifferentiableAt RModel STModel (fun s:ℝ=>V (s,x)) t ∧
      H.g (V (t,x)) (velocity (fun s:ℝ=>V (s,x)) t) (velocity (fun s:ℝ=>V (s,x)) t)=0)
    (angle:W→X)(ac:Continuous angle)(clock:ℝ→W→ℝ)
    (cc:Continuous (fun z:ℝ×W=>clock z.1 z.2))
    (df:∀s w,MDifferentiableAt I STModel (fun z:W=>V (clock s z,angle z)) w):
    let f:=fun s z=>V (clock s z,angle z)
    ∀s t w (l r:TangentSpace I w),H.g (f s w) (mfderiv I STModel (f s) w l) (mfderiv I STModel (f s) w r)=
      H.g (f t w) (mfderiv I STModel (f t) w l) (mfderiv I STModel (f t) w r):=by
  classical
  intro f s t w l r
  let val:=fun u:ℝ=>H.g (f u w) (mfderiv I STModel (f u) w l) (mfderiv I STModel (f u) w r)
  have localValue:IsLocallyConstant val:=by
    apply (IsLocallyConstant.iff_eventually_eq val).mpr
    intro u
    let p:=f u w
    obtain ⟨A⟩:=H.the_original_ordinary_null_sheet_produces_a_genuine_foliation_room_which_is_smooth_on_fixed_open_neighborhoods_and_reads_the_same_actual_screen_metric p (vr _)
    let read:=fun m:M=>(A.read m).2.1
    have factor:=physical_ordinary_angle_form_pulls_back_the_metric_on_a_source_of_any_native_model (X:=W) A (vr _) I
    obtain ⟨O,cut,op,po⟩:=_root_.mem_nhds_iff.mp factor
    let h:=clock u w
    have inside:∀ᶠ z:ℝ×X in 𝓝 (h,angle w),V z∈A.domain∩O:=vc.continuousAt.tendsto.eventually ((A.open_domain.inter op).mem_nhds ⟨A.center_mem,po⟩)
    obtain ⟨J,nJ,Y₁,nY,pair⟩:=mem_nhds_prod_iff.mp inside
    obtain ⟨ε,ep,ball⟩:=Metric.mem_nhds_iff.mp nJ
    let B:=Ioo (h-ε) (h+ε)
    have center:h∈B:=⟨by linarith,by linarith⟩
    have bounded:B⊆J:=by
      intro b hb
      apply ball
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith [hb.1],by linarith [hb.2]⟩
    have point(x:X)(hx:x∈Y₁)(a:ℝ)(ha:a∈B):V (a,x)∈A.domain∩O:=pair ⟨bounded ha,hx⟩
    have arc(x:X)(hx:x∈Y₁)(a b:ℝ)(ha:a∈B)(hb:b∈B)(le:a≤b):read (V (b,x))=read (V (a,x)):=by
      apply A.angular_constant a b le (fun m:ℝ=>V (m,x)) (vc.comp (continuous_id.prodMk continuous_const)).continuousOn
      · intro n hn
        exact (point x hx n ⟨lt_of_lt_of_le ha.1 hn.1,lt_of_le_of_lt hn.2 hb.2⟩).1
      · intro n _;exact (vr (n,x)).1
      · intro n _;exact null n x
    have meet(x:X)(hx:x∈Y₁)(a b:ℝ)(ha:a∈B)(hb:b∈B):read (V (a,x))=read (V (b,x)):=by
      rcases le_total a b with l|l
      · exact (arc x hx a b ha hb l).symm
      · exact arc x hx b a hb ha l
    have xw:angle w∈Y₁:=mem_of_mem_nhds nY
    have uni:∀ᶠ v:ℝ in 𝓝 u,clock v w∈B:=(cc.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds center)
    filter_upwards [uni] with v hv
    have move (a:ℝ) (ha:clock a w∈B):∀ᶠ y in 𝓝 w,clock a y∈B:=(cc.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds ha)
    have equal:(read∘f v)=ᶠ[𝓝 w](read∘f u):=by
      filter_upwards [ac.continuousAt.tendsto.eventually nY,move v hv,move u center] with y hy h1 h2
      exact meet (angle y) hy _ _ h1 h2
    have form(a:ℝ)(ha:clock a w∈B):val a=A.actualNativeAngleMetric (read (f a w))
        (mfderiv I 𝓘(ℝ,ℝ×ℝ) (read∘f a) w l) (mfderiv I 𝓘(ℝ,ℝ×ℝ) (read∘f a) w r):=
      cut (point (angle w) xw _ ha).2 (f a) w rfl (df a w) (Eventually.of_forall fun y=>(vr (clock a y,angle y)).1) l r
    have e0:read (f v w)=read (f u w):=equal.self_of_nhds
    rw [form v hv,form u center,e0,equal.mfderiv_eq (I:=I) (I':=𝓘(ℝ,ℝ×ℝ))] <;> rfl
  exact localValue.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ s) (mem_univ t)

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.any_continuous_deformation_of_native_time_cuts_along_the_same_actual_null_clocks_leaves_their_full_physical_pullback_metric_unchanged
