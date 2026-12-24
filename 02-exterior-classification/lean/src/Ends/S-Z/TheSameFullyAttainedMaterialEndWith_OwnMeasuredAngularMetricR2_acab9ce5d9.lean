import C30RSeatEndsARealSmoothReciprocalMiddleGainOnTheSameMaterialAngleKeepsEverySignedFourDimensionalSpacetimeInverseOfItsBalancedPhysicalNormalExponentialR3
import C30RSeatEndsTheMeasuredObserverForAWhollyAttainedOriginalComponentKeepsTheActualPositiveAngularImmersionAndItsNativeAmbientInverseInTheSameAxisGaugeR2
import C30RSeatEndsTheActualPositiveAngularPeriodOfAWhollyAttainedCountedReferencePaysItsOwnConstantNonzeroPhysicalNormalRateAndASmoothFiniteTimeGaugeAtEveryOriginalMarkR4
import C30RSeatEndsTheWholePhysicallyAttainedAngularBodyOfTheGivenEndPaysOneActualPositiveNormalWedgeOfItsOwnBalancedFrameWithEveryOriginalGeodesicFlightAndChronologicalFibreR2
open Set Function Filter Topology MeasureTheory
open scoped Topology Manifold ContDiff Interval
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The physical boost is balanced by averaging its measured logarithmic
gain over that same positive time.  This is a smooth normalization on the
original angular material region, not an assumed eigenfunction, round
sphere, or additional choice of material label. -/
theorem the_positive_return_of_this_counted_wholly_attained_end_produces_a_bismooth_signed_spacetime_tube_for_its_very_same_normalized_full_time_physical_writer_and_positive_angular_metric
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)
 (x:SpaceModel)(xR:H.R<‖x‖)(c:edgeComponents R.sectionSet)
 (φ:↥c.val→H.originalPhysicalSeparatedDoubleSurface)(emb:IsOpenEmbedding φ)
 (kc:IsCompact (range φ))(kn:IsConnected (range φ))
 (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
 (D:PhysicalReferenceForOneOriginalMark R c)(reg:OriginalAttainedMarkedPhysicalCountingSource R c φ B D)
 (T:ℝ)(tp:0<T)(period:∀y,D.P.eval T y=y):
 let X:=H.originalPhysicalSeparatedDoubleSurface;let I:=𝓘(ℝ,ℝ×ℝ)
 ∃ch:ChartedSpace (ℝ×ℝ) X,letI :ChartedSpace (ℝ×ℝ) X:=ch
 ∃(h:X→ℝ)(a:ℝ),let κ:=Real.log a/T
 let g:=theGenuineMarkedMiddleGain B h
 let w:=fun m:X=>(∫s in (0:ℝ)..T,Real.log (g s m))/T
 IsManifold I ∞ X ∧ (∀m,0<h m) ∧ 1<a ∧ 0<κ ∧
 (∀m∈range φ,ContMDiffAt I RModel ∞ w m) ∧
 (ContMDiff I STModel ∞ (fun m:X=>m.val.point) ∧
    ContMDiff (RModel.prod I) I ∞ (fun z:ℝ×X=>H.originalDoubleKillingLabel z.1 z.2) ∧
    ∀m∈range φ,SameOriginalMaterialObserverLegReading H B h m ∧
      MaterialRoomAt (fun z:ℝ×ℝ×X=>H.actualExpBase (originalCornerNormalPhase (fun v:X=>v.val.point)
        (fun v:X=>(B v).gaugedOutgoing (h v)) (fun v:X=>(B v).gaugedIncoming (h v)) z.2.2 z.1 z.2.1)) (0,0,m) ∧
      ContMDiffAt I 𝓘(ℝ,SpaceTimeModel) ∞ (fun v:X=>Real.exp (-w v) • chartForward m.val.point v.val.point ((B v).gaugedOutgoing (h v))) m ∧
      ContMDiffAt I 𝓘(ℝ,SpaceTimeModel) ∞ (fun v:X=>Real.exp (w v) • chartForward m.val.point v.val.point ((B v).gaugedIncoming (h v))) m) ∧
 (let J:=fun (r l:ℝ)(m:X)=>originalCornerNormalPhase (fun z:X=>z.val.point)
    (fun z:X=>(B z).gaugedOutgoing (h z)) (fun z:X=>(B z).gaugedIncoming (h z)) m
    (r*Real.exp l*Real.exp (-w m)) (r*Real.exp (-l)*Real.exp (w m))
  ∃δ>0,∀r∈Ioo 0 δ,∀y:↥c.val,(∀l:ℝ,(∃v,H.Flight 1 (J r l (φ y)) v) ∧ H.actualExpBase (J r l (φ y))∈H.outside) ∧
   ∀s t:ℝ,s<t→Chronological H.g H.timeDirection (H.actualExpBase (J r s (φ y))) (H.actualExpBase (J r t (φ y)))) ∧
 (let K:TopologicalSpace.Opens X:=⟨range φ,emb.isOpen_range⟩
  let q:=fun m:X=>m.val.point
  let Y:=fun z:(ℝ×ℝ)×↥K=>H.actualExpBase (originalCornerNormalPhase q
     (fun m=>(B m).gaugedOutgoing (h m)) (fun m=>(B m).gaugedIncoming (h m)) z.2.val
     (z.1.1*Real.exp (-w z.2.val)) (z.1.2*Real.exp (w z.2.val)))
  (∀m:X,∀v:ℝ×ℝ,v≠0→0<H.g (q m) (mfderiv I STModel q m v) (mfderiv I STModel q m v)) ∧
  ∀m:↥K,∀ᶠ z:(ℝ×ℝ)×↥K in 𝓝 (0,m),∃E:OpenPartialHomeomorph ((ℝ×ℝ)×↥K) M,
    z∈E.source ∧ Y=ᶠ[𝓝 z]E ∧ ContMDiffAt (I.prod I) STModel ∞ Y z ∧ ContMDiffAt STModel (I.prod I) ∞ E.symm (Y z)) ∧
 (∀s y,g s (φ y)*Real.exp (w (φ (D.P.eval s y))-w (φ y))=Real.exp (κ*s)) ∧
 ∀s y,∀A B':ℝ,let p:=fun (m:X)(u v:ℝ)=>H.actualExpBase (m.val.point,
   (u*Real.exp (-w m)) • (B m).gaugedOutgoing (h m)+(v*Real.exp (w m)) • (B m).gaugedIncoming (h m))
 p (φ y) A B'∈H.outside→H.flow.eval s (p (φ y) A B')=
 p (φ (D.P.eval s y)) (Real.exp (κ*s)*A) (Real.exp (-(κ*s))*B'):=by
 classical
 intro X I
 let P:=H.originalDoubleKillingLabel
 let q:=fun m:X=>m.val.point
 obtain ⟨eqv,a,gt,reads⟩:=a_positive_angular_return_of_the_same_wholly_attained_counted_end_has_one_mark_and_gauge_independent_strictly_expanding_normal_multiplier R x xR c φ emb.isOpen_range kn B D reg T tp period
 obtain ⟨ch,O,_,h,man,qs,wr,pos,ps,_,oo,around,_,hp,_,sys,axes⟩:=
    the_one_actual_observer_of_an_original_compact_attained_corner_body_keeps_its_very_own_ambient_reciprocal_positive_metric_and_native_physical_normal_legs H (range φ) kc B
 letI :ChartedSpace (ℝ×ℝ) X:=ch
 letI :IsManifold I ∞ X:=man
 let V:=q ⁻¹' O
 let W:=range φ
 let g:=theGenuineMarkedMiddleGain B h
 let k:=fun m:X=>(B m).gaugedOutgoing (h m)
 let n:=fun m:X=>(B m).gaugedIncoming (h m)
 let κ:=Real.log a/T
 let w:=fun m:X=>(∫s in (0:ℝ)..T,Real.log (g s m))/T
 have wv(m:X)(hm:m∈W):m∈V:=around ⟨m,hm,rfl⟩
 have inv(s:ℝ)(m:X)(hm:m∈W):P s m∈W:=by obtain ⟨y,rfl⟩:=hm;exact ⟨_,eqv s y⟩
 have joint:=the_actual_measured_stationary_normal_gain_is_jointly_smooth_where_its_source_and_recipient_lie_in_the_one_physical_observer_footprint H q P k n V qs ps (fun _ _=>rfl) (fun m hm=>(axes m hm).1)
 have smooth(z:ℝ×X)(hz:z.2∈W):ContMDiffAt (RModel.prod I) RModel ∞ (fun z:ℝ×X=>g z.1 z.2) z:=joint z (wv _ hz) (wv _ (inv _ _ hz))
 obtain ⟨gp,_,mul,fly⟩:=on_the_actual_attained_material_middle_every_exterior_value_of_its_registered_normal_exponential_translates_with_the_true_stationary_clock_and_measured_gain B h hp sys
 have smw(m:X)(hm:m∈W):ContMDiffAt I RModel ∞ w m:=
   one_true_positive_normal_scale_smooth_on_an_open_angular_room_has_a_smooth_finite_time_mean_on_that_same_room T tp (fun z:ℝ×X=>g z.1 z.2) W emb.isOpen_range (fun s _ z _=>gp s z) (fun s _ z hz=>smooth (s,z) hz) m hm
 have gc:Continuous (fun z:ℝ×↥c.val=>g z.1 (φ z.2)):=by
   rw [continuous_iff_continuousAt];intro z
   let trans:ℝ×↥c.val→ℝ×X:=fun u=>(u.1,φ u.2)
   let gain:ℝ×X→ℝ:=fun v=>g v.1 v.2
   have inside:ContinuousAt trans z:=(continuous_fst.prodMk (emb.continuous.comp continuous_snd)).continuousAt
   have inOuter:ContinuousAt gain (trans z):=(smooth _ (mem_range_self _)).continuousAt
   change ContinuousAt (gain∘trans) z
   exact Filter.Tendsto.comp inOuter inside
 have law(s t:ℝ)(y:↥c.val):g (s+t) (φ y)=g t (φ y)*g s (φ (D.P.eval t y)):=by rw [eqv];exact mul s t _
 have price(y:↥c.val):g T (φ y)=a:=by
   change 2*H.g (P T (φ y)).val.point (H.framePush T (q (φ y)) (k (φ y))) (n (P T (φ y)))=a
   have fx:P T (φ y)=φ y:=(eqv T y).symm.trans (congrArg φ (period y))
   rw [fx]
   exact (reads y (h (φ y)) (hp _)).2.2
 have rate:= (one_true_continuous_positive_stationary_gain_with_its_own_normal_period_price_has_an_exact_exponential_angular_normalization_on_the_same_original_component D.P.eval (fun s y=>g s (φ y)) gc (fun s y=>gp s _) law T a tp price).2
 have frameCharge(m:X)(hm:m∈W):SameOriginalMaterialObserverLegReading H B h m ∧
      MaterialRoomAt (fun z:ℝ×ℝ×X=>H.actualExpBase (originalCornerNormalPhase q k n z.2.2 z.1 z.2.1)) (0,0,m) ∧
      ContMDiffAt I 𝓘(ℝ,SpaceTimeModel) ∞ (fun v:X=>Real.exp (-w v) • chartForward (q m) (q v) (k v)) m ∧
      ContMDiffAt I 𝓘(ℝ,SpaceTimeModel) ∞ (fun v:X=>Real.exp (w v) • chartForward (q m) (q v) (n v)) m:=by
   have leg:=axes m (wv m hm)
   obtain ⟨a',b',sa,sb,ap,bp,ez,sp,rr⟩:=leg.2
   have exp:ContMDiff RModel RModel ∞ Real.exp:=contMDiff_iff_contDiff.mpr Real.contDiff_exp
   have pos:ContMDiffAt I RModel ∞ (fun z:X=>Real.exp (w z)) m:=exp.contMDiffAt.comp m (smw m hm)
   have neg:ContMDiffAt I RModel ∞ (fun z:X=>Real.exp (-w z)) m:=exp.contMDiffAt.comp m (smw m hm).neg
   refine ⟨⟨a',b',sa,sb,ap,bp,ez,sp.continuousAt,rr⟩,?_,?_,?_⟩
   · exact a_single_original_registered_material_normal_chart_in_its_observer_gauge_has_its_four_dimensional_inverse_on_the_actual_separated_angular_body B h m a' b' sa sb ap bp ez rr
   · exact neg.smul leg.1.1
   · exact pos.smul leg.1.2
 have tube:=the_entire_normal_log_line_over_every_mark_of_the_same_wholly_attained_physical_component_has_original_flights_and_is_strictly_ordered_in_its_one_true_exterior_wedge R x xR c φ emb kc kn B D reg h w hp
 let K:TopologicalSpace.Opens X:=⟨range φ,emb.isOpen_range⟩
 let old:=fun z:(ℝ×ℝ)×↥K=>H.actualExpBase (originalCornerNormalPhase q k n z.2.val z.1.1 z.1.2)
 have full:=the_whole_original_open_set_of_actually_attained_physical_origins_keeps_the_two_normal_exponential_with_its_own_smooth_inverse_near_its_actual_angular_zero_section H K B h wr (fun m hm=>(frameCharge m hm).1)
 have wc:ContMDiff I RModel ∞ (fun z:↥K=>w z.val):=by
   intro z
   exact (smw z.val z.property).comp z (contMDiff_subtype_val (U:=K) z)
 refine ⟨ch,h,a,man,hp,gt,div_pos (Real.log_pos gt) tp,smw,⟨qs,ps,frameCharge⟩,tube,⟨pos,?_⟩,rate,?_⟩
 · intro m
   exact the_angular_gauge_of_one_and_the_same_smooth_material_double_normal_writer_preserves_its_four_dimensional_smooth_local_inverse_on_a_whole_signed_neighbourhood old (fun z:↥K=>w z.val) wc m (full m)
 
 intro s y A B' p inDOC
 let m:=φ y;let j:=φ (D.P.eval s y)
 have hit:P s m=j:=(eqv s y).symm
 have eq:g s m*Real.exp (w j-w m)=Real.exp (κ*s):=rate s y
 have first:g s m*(A*Real.exp (-w m))=(Real.exp (κ*s)*A)*Real.exp (-w j):=by
   rw [←eq,show w j-w m=w j+(-w m) by ring,Real.exp_add,Real.exp_neg (w j)]
   field_simp <;> ring
 have second:B'*Real.exp (w m)/g s m=(Real.exp (-(κ*s))*B')*Real.exp (w j):=by
   rw [Real.exp_neg (κ*s),←eq,Real.exp_sub]
   field_simp [(gp s m).ne'] <;> ring
 have move:=fly s m (A*Real.exp (-w m)) (B'*Real.exp (w m)) inDOC
 change H.flow.eval s (p m A B')=p j (Real.exp (κ*s)*A) (Real.exp (-(κ*s))*B')
 let j₀:=fun (m:X)(A B':ℝ)=>H.actualExpBase (q m,A • k m+B' • n m)
 change H.flow.eval s (j₀ m (A*Real.exp (-w m)) (B'*Real.exp (w m)))=
    j₀ (P s m) (g s m*(A*Real.exp (-w m))) (B'*Real.exp (w m)/g s m) at move
 rw [hit,first,second] at move
 exact move
end
end EMClassification.C30RSeatEnds

#print axioms EMClassification.C30RSeatEnds.the_positive_return_of_this_counted_wholly_attained_end_produces_a_bismooth_signed_spacetime_tube_for_its_very_same_normalized_full_time_physical_writer_and_positive_angular_metric
