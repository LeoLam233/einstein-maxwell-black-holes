import C30RSeatEndsTheSameActualHorizontalSharpMetricOnEveryPhysicalAnnulusEvaluatesOneSmoothEightReadingFunctionOfItsOriginalMetricStationaryCovectorAndThreeTrueErnstFieldsThroughoutTheClosedParameterIntervalR3

namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology Metric Matrix Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryPrimitive Tod3.Recovery Tod3.StationaryTransform Tod3.StationaryRicci Tod4
open scoped Topology ContDiff Matrix Manifold BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Data₄" => (ℝ×ℝ×ℝ×ℝ)
local notation "Data₈" => (Fin 8→ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

private def tod6_realScaleBook(z:ℝ×Data₄):Data₈:=
 ![z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2,0,0,0]

private def tod6_realScale(z:ℝ×Data₄):ℝ:=actualSharpEightD (tod6_realScaleBook z)/actualSharpEightQ (tod6_realScaleBook z)

private theorem tod6_realScale_reading_on_the_same_physical_event
 {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H)(s:ℝ)(x:M):
 c30rGlobalL Q s x=tod6_realScale (s,(c30rOriginalF H x,Q.a x,Q.b x,Q.ψ x)):=by
 let p:=tod6_realScaleBook (s,(c30rOriginalF H x,Q.a x,Q.b x,Q.ψ x))
 have d:actualPhysicalD H Q.a Q.b Q.ψ s x=actualSharpEightD p:=by
   unfold actualPhysicalD actualPhysicalChi actualPhysicalErnst denominator Complex.normSq
   simp [p,tod6_realScaleBook,actualSharpEightD,c30rOriginalF,Complex.div_ofNat_re,Complex.div_ofNat_im] <;> ring
 change actualPhysicalD H Q.a Q.b Q.ψ s x / _=actualSharpEightD p / actualSharpEightQ p
 rw [d];rfl

/-- Compactness is taken in the four *actual physical scalar readings*. The
bound therefore works on a signed neighbourhood of a missing corner without
evaluating the spacetime metric at a fictitious point. -/
theorem c30rTod6_the_original_positive_finite_material_face_has_one_true_Ernst_factor_cap_for_the_actual_base_unit_normal_through_the_whole_canonical_interval
 {H:ClassificationInput (M:=M) (S:=S)}(Q:ActualNormalizedErnstPotentials H)(X:E→M)
 (x:E)(U:Set E)(ou:IsOpen U)(xu:x∈U)(R:E→Data₄)
 (cont:ContinuousAt R x)(norm₀:(R x).1≤0)
 (real:∀z∈U,0<z 0→0<z 1→R z=(c30rOriginalF H (X z),Q.a (X z),Q.b (X z),Q.ψ (X z))):
 ∃r>0,∃c>0,∃C>0,ball x r⊆U ∧ ∀z∈ball x r,0<z 0→0<z 1→∀s∈Icc (0:ℝ) 1,
 c≤(c30rGlobalL Q s (X z))^(1/3:ℝ) ∧ (c30rGlobalL Q s (X z))^(1/3:ℝ)≤C ∧ 0<c30rGlobalL Q s (X z):=by
 classical
 let K:Set Data₄:=closedBall (R x) 1 ∩ {p:Data₄|p.1≤1/2}
 have kc:IsCompact K:=(isCompact_closedBall (R x) 1).of_isClosed_subset
    (isClosed_closedBall.inter (isClosed_le continuous_fst continuous_const)) inter_subset_left
 have mem: R x∈K:=⟨mem_closedBall_self zero_le_one,show (R x).1≤(1/2:ℝ) from norm₀.trans (by norm_num)⟩
 let D:Set (ℝ×Data₄):=(Icc (0:ℝ) 1)×ˢK
 have compact:IsCompact D:=isCompact_Icc.prod kc
 have ne:D.Nonempty:=⟨(0,R x),⟨⟨le_rfl,zero_le_one⟩,mem⟩⟩
 have bc:Continuous tod6_realScaleBook:=by
   apply continuous_pi;intro i;fin_cases i <;> simp only [tod6_realScaleBook,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] <;> fun_prop
 have atz(z:ℝ×Data₄)(hz:z∈D):0<tod6_realScale z ∧ ContinuousAt (fun w=>(tod6_realScale w)^(1/3:ℝ)) z:=by
   let p:=tod6_realScaleBook z
   have fit:p∈actualSharpEightOpen:=actual_sharp_eight_physical_readings_are_smooth_on_their_true_positive_parameter_room.2.2 p hz.1 hz.2.2
   have pos:0<tod6_realScale z:=div_pos fit.2.2 fit.2.1
   have coeff:ContinuousAt (fun w:Data₈=>actualSharpEightD w/actualSharpEightQ w) p:=by
     have hd:Continuous actualSharpEightD:=by unfold actualSharpEightD;fun_prop
     have nz:1+p 0≠0:=fit.1.ne'
     have a:ContinuousAt (fun w:Data₈=>(1-w 0)/(1+w 0)) p:=
       (continuousAt_const.sub ((continuous_apply (0:Fin 8)).continuousAt)).div (continuousAt_const.add ((continuous_apply (0:Fin 8)).continuousAt)) nz
     have hq:ContinuousAt actualSharpEightQ p:=continuousAt_const.sub (a.mul (continuous_apply (1:Fin 8)).continuousAt)
     exact hd.continuousAt.div hq fit.2.1.ne'
   have co:ContinuousAt tod6_realScale z:=by
     change ContinuousAt ((fun w:Data₈=>actualSharpEightD w/actualSharpEightQ w) ∘ tod6_realScaleBook) z
     exact coeff.comp (x:=z) bc.continuousAt
   exact ⟨pos,co.rpow_const (Or.inr (by norm_num))⟩
 let price:=fun w:ℝ×Data₄=>(tod6_realScale w)^(1/3:ℝ)
 have regular:ContinuousOn price D:=fun z hz=>(atz z hz).2.continuousWithinAt
 obtain ⟨u,hu,lo⟩:=compact.exists_isMinOn (f:=price) ne regular
 obtain ⟨v,hv,hi⟩:=compact.exists_isMaxOn (f:=price) ne regular
 have centre:(R x).1<(1/2:ℝ):=by linarith only [norm₀]
 have within:∀ᶠz in 𝓝 x,R z∈ball (R x) 1 ∧ (R z).1<1/2:=
   (cont.tendsto.eventually (ball_mem_nhds _ zero_lt_one)).and
     (cont.fst.tendsto.eventually (Iio_mem_nhds centre))
 have all:U ∩ {z:E | R z∈ball (R x) 1 ∧ (R z).1<1/2} ∈𝓝 x:= inter_mem (ou.mem_nhds xu) within
 obtain ⟨r,rp,small⟩:=Metric.mem_nhds_iff.mp all
 refine ⟨r,rp,price u,Real.rpow_pos_of_pos (atz u hu).1 _,price v,Real.rpow_pos_of_pos (atz v hv).1 _,fun z hz=>(small hz).1,?_⟩
 intro z hz za zb s hs
 have wz:=small hz
 have y:(s,R z)∈D:=⟨hs,Metric.ball_subset_closedBall wz.2.1,wz.2.2.le⟩
 rw [tod6_realScale_reading_on_the_same_physical_event,←real z wz.1 za zb]
 exact ⟨lo y,hi y,(atz _ y).1⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_original_positive_finite_material_face_has_one_true_Ernst_factor_cap_for_the_actual_base_unit_normal_through_the_whole_canonical_interval
