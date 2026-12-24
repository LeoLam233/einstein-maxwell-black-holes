import TOD6_OTHER_END_ACTUAL_C30R_ANY_GENUINE_SMOOTH_NORMAL_EXPONENTIAL_IN_A_MATERIAL_CHART_HAS_ITS_OWN_INVERSE_READERS_AND_ITS_ACTUAL_PHYSICAL_CONE_QUADRATIC_FORMS_ARE_CONTINUOUS_ON_ONE_OPEN_ROOM_R6
import TOD6_OTHER_END_ACTUAL_C30R_EVERY_BALANCED_EVENT_AND_EVERY_REAL_STATIONARY_TRANSLATE_IN_ONE_ORIGINAL_NORMAL_ROOM_PAYS_BOTH_GLOBAL_MATCHING_CLOCK_PRICES_IN_ITS_OWN_NATIVE_SCALED_PHYSICAL_FRAME_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

open Tod4
/-- Pointwise zero-axis original physical rows suffice; the continuous room,
both inverse-coordinate derivatives and their invertibility are outputs of the
same genuine normal chart. No low-frequency estimates, and in particular no
boundedness of the norm of the physical chart derivative after translation. -/
theorem ClassificationInput.the_two_signed_zero_normal_columns_of_one_actual_written_inverse_supply_every_nearby_balanced_events_own_uniform_native_dual_clock_margin_and_radial_ratio_for_all_stationary_time
    (H:ClassificationInput (M:=M) (S:=S)) {Y:Type*}[NormedAddCommGroup Y][NormedSpace ℝ Y][FiniteDimensional ℝ Y]
    (p:M)(I:OpenPartialHomeomorph (ℝ×ℝ×Y) SpaceTimeModel)(z:ℝ×ℝ×Y)(iz:z∈I.source)
    (ip:I z∈(extChartAt STModel p).target)(ws:ContDiffAt ℝ ∞ I z)(vs:ContDiffAt ℝ ∞ I.symm (I z))
    (κ:ℝ)(kp:0<κ)(D0:SpaceTimeModel≃L[ℝ](ℝ×ℝ×Y)):
    let E:=ℝ×ℝ×Y; let e:=extChartAt STModel p
    let Z:=e.symm∘I;let J:=I.symm∘e
    let A:=fun m:M=>(J m).1;let B:=fun m:M=>(J m).2.1
    let G:=chartB (coordTensor H.g p) (I z);let obs:=writtenTime H.timeDirection p (I z)
    let D:=fderiv ℝ I z;let k:=D (1,(0,0));let n:=D (0,(1,0))
    G k k=0→G n n=0→0<G k n→G k obs<0→0<G n obs→
    (∀u:Y,G (D (0,(0,u))) k=0 ∧ G (D (0,(0,u))) n=0)→
    ∃c>0,∃C>0,∀ᶠ x:E in 𝓝 z,∀r:ℝ,0<r→x.1=r→x.2.1=r→∀s:ℝ,
      let q:=H.flow.eval s (Z x)
      let tm:=fun a:M=>(Real.log (A (H.flow.eval (-s) a))-Real.log (B (H.flow.eval (-s) a)))/(2*κ)+s
      let rd:=fun a:M=> -(Real.log (A (H.flow.eval (-s) a))+Real.log (B (H.flow.eval (-s) a)))/2
      ∃L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        (∀v,L v=chartForward q q (H.framePush s (Z x)
          (mfderiv 𝓘(ℝ,E) STModel (fun h:E=>Z (x+h)) 0 (D0 v)))) ∧
        let T:=fderiv ℝ (actualGraphWriteOwnEndClock q L tm) 0
        let R:=fderiv ℝ (actualGraphWriteOwnEndClock q L rd) 0
        Metric.ball T (c*‖T‖)⊆H.actualGraphOwnScaledTemporalCone q L ∧ ‖R‖≤C*‖T‖:=by
  classical
  intro E e Z J A B G obs D k n kk nn kn ko no screen
  obtain ⟨W,wo,zw,_,_,first,sq,dir⟩:=
    H.a_genuine_written_four_dimensional_inverse_room_has_its_own_coordinate_readers_and_its_own_jointly_continuous_original_metric_and_observer p I z iz ip ws vs
  let X:=↥W
  let z' : X := ⟨z,zw⟩
  let F:=fun x:X=>fun v:E=>Z ((x:E)+v)
  let j:=fun x:X=>F x 0
  let L:=fun x:X=>mfderiv 𝓘(ℝ,E) STModel (F x) 0
  let da:=ContinuousLinearMap.fst ℝ ℝ (ℝ×Y)
  let db:E→L[ℝ]ℝ:=(ContinuousLinearMap.fst ℝ ℝ Y).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×Y))
  let enc:=fun w:X×E=>((w.1:E),w.2)
  have ce:Continuous enc:=(continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have maps(w:X×E):enc w∈W×ˢ(univ:Set E):=⟨w.1.property,mem_univ _⟩
  have cG:Continuous (fun w:X×E=>H.g (j w.1) (L w.1 w.2) (L w.1 w.2)):=sq.comp_continuous ce maps
  have cD:Continuous (fun w:X×E=>H.g (j w.1) (L w.1 w.2) (H.timeDirection (j w.1))):=dir.comp_continuous ce maps
  have one:∀x∈({z'}:Set X),Injective (L x) ∧
      let a:=L x (1,(0,0));let b:=L x (0,(1,0))
      H.g (j x) a a=0 ∧ H.g (j x) b b=0 ∧ 0<H.g (j x) a b ∧
      FutureCausal H.g H.timeDirection (j x) a ∧ FutureCausal H.g H.timeDirection (j x) (-b) ∧
      ∀u:Y,H.g (j x) (L x (0,(0,u))) a=0 ∧ H.g (j x) (L x (0,(0,u))) b=0:=by
    rintro x (hx:x∈({z'}:Set X));have xz:x=z':=hx;subst x
    have h:=first z zw
    have q:=h.2.2.2.2.2.2
    let v:E:=(1,(0,0));let w:E:=(0,(1,0))
    have a0:H.g (j z') (L z' v) (L z' v)=0:=(q v v).1.trans kk
    have b0:H.g (j z') (L z' w) (L z' w)=0:=(q w w).1.trans nn
    have ab:0<H.g (j z') (L z' v) (L z' w):=lt_of_lt_of_eq kn (q v w).1.symm
    have ao:H.g (j z') (L z' v) (H.timeDirection (j z'))<0:=lt_of_eq_of_lt (q v v).2 ko
    have bo:0<H.g (j z') (L z' w) (H.timeDirection (j z')):=lt_of_lt_of_eq no (q w w).2.symm
    refine ⟨h.2.2.2.2.1.injective,a0,b0,ab,⟨a0.le,ao⟩,⟨?_,?_⟩,?_⟩
    · simpa only [map_neg,neg_apply,neg_neg] using b0.le
    · simpa only [map_neg,neg_apply,neg_lt_zero] using bo
    · intro u
      exact ⟨(q (0,(0,u)) v).1.trans (screen u).1,(q (0,(0,u)) w).1.trans (screen u).2⟩
  obtain ⟨U,uo,ku,c,cp,C,Cp,inside⟩:=
    H.all_stationary_translates_of_the_same_balanced_original_normal_room_supply_the_two_native_scaled_prices_of_one_actual_matching_clock
      {z'} (isCompact_singleton) κ kp D0 F A B cG cD one
  let O:=(Subtype.val:X→E) '' U
  have oo:IsOpen O:=wo.isOpenMap_subtype_val U uo
  have zo:z∈O:=⟨z',ku (mem_singleton z'),rfl⟩
  refine ⟨c,cp,C,Cp,?_⟩
  filter_upwards [oo.eventually_mem zo] with x hx
  rcases hx with ⟨w,wu,rfl⟩
  intro r rp ha hb s
  have h:=first w.val w.property
  have read:J (F w 0)=w.val:=h.2.1
  have ar:A (F w 0)=r:=(congrArg (fun v:E=>v.1) read).trans ha
  have br:B (F w 0)=r:=(congrArg (fun v:E=>v.2.1) read).trans hb
  have re:HasFDerivAt (J ∘ F w) (ContinuousLinearMap.id ℝ E) 0:=h.2.2.2.2.2.1
  have ad:HasFDerivAt (A∘F w) da 0:=by
    have hda:=da.hasFDerivAt.comp 0 re
    rw [ContinuousLinearMap.comp_id] at hda
    exact hda
  have bd:HasFDerivAt (B∘F w) db 0:=by
    have hdb:=db.hasFDerivAt.comp 0 re
    rw [ContinuousLinearMap.comp_id] at hdb
    exact hdb
  have ma:MDifferentiableAt 𝓘(ℝ,E) RModel da (J (F w 0)):=mdifferentiableAt_iff_differentiableAt.mpr da.differentiableAt
  have mb:MDifferentiableAt 𝓘(ℝ,E) RModel db (J (F w 0)):=mdifferentiableAt_iff_differentiableAt.mpr db.differentiableAt
  have endp:=inside w wu r rp ar br ad bd h.2.2.1 h.2.2.2.2.1
    (ma.comp _ h.2.2.2.1) (mb.comp _ h.2.2.2.1) s
  rcases endp with ⟨L',frame,cone⟩
  have fw : F w 0=Z w.val := by change Z (w.val+0)=Z w.val;rw [add_zero]
  refine ⟨L',?_,?_⟩
  · intro v
    let V:SpaceTimeModel:=mfderiv 𝓘(ℝ,E) STModel (F w) 0 (D0 v)
    let row:=fun m:M=>chartForward (H.flow.eval s m) (H.flow.eval s m) (H.framePush s m V)
    exact (show L' v=row (F w 0) from frame v).trans (congrArg row fw)
  · simpa only [fw,Function.comp_def] using cone
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_two_signed_zero_normal_columns_of_one_actual_written_inverse_supply_every_nearby_balanced_events_own_uniform_native_dual_clock_margin_and_radial_ratio_for_all_stationary_time
