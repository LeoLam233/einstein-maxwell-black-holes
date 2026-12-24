import C30RSeatEndsTheGenuineScaledChargedExtremeEndHasAnExplicitInverseInEachInstalledSignedSwitchChartAndReadsTheSamePhysicalEventOnItsWholePositiveRatioWindowR3
import C30RSeatEndsEveryActualClosedInnerSwitchPointHasItsGenuineSignedPageRatioInOneFixedCompactTimeZeroWindowAndShrinksIntoTheOriginalPhysicalNormalRoomR2
import C30RSeatEndsEveryRealCanonicalClosedSwitchOfTheSameGenuineCofinalDegenerateHorizonHasOneUniformRadiusForTheTrueGraphPressuresAndBothPhysicalPowerBarrierMeanCurvatureSignsR2

namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Tod4 Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)

variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][TopologicalSpace C][ChartedSpace Ω C]
variable {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)
theorem the_actual_retained_degenerate_point_on_its_original_material_orbit_has_a_true_open_unit_ratio_four_dimensional_reader_in_the_same_unmodified_region_at_every_unbounded_stationary_time
 (N:RestActualOriginalPhysicalEndReceipt H τ)(e:OpenPartialHomeomorph Q (ℝ×C))(q:Q)(qe:q∈e.source)
 (O:Set Q)(oo:IsOpen O)(qo:q∈O)(V:ℝ→ℝ×C→M)(Γ:C→ℝ)(Φ:C×ℝ→C)(P:StationaryFlow C)
 (σ l η T:ℝ)(sg:σ^2=1)(gs:Continuous Γ)(pc:Continuous (fun t:ℝ×C=>P.eval t.1 t.2))
 (invP:∀t y,Γ (P.eval t y)=Γ y)(invΦ:∀t y,Γ (Φ (y,t))=Γ y)
 (comm:∀s t y,P.eval s (Φ (y,t))=Φ (P.eval s y,t))
 (flight:∀r∈Ioo (0:ℝ) η,∀v:ℝ×C,∀t:ℝ,H.flow.eval t (V r v)=V r (v.1+σ*t,P.eval (σ*t) v.2))
 (event:∀s>l,∀y,(N.product (0,e.symm (s,y))).val=V (Γ y*Real.exp (-s)) (-Real.exp s,Φ (y,s)))
 (k:C):
 let old:=(e q).2
 let ε:=Real.exp (-(e q).1)
 let a:=c30rTod5CanonicalTravelSlots
 let c:=chartAt Ω k
 let z:=a.symm (σ*ε*T,(1:ℝ),c (P.eval (σ*T) old))
 let r:=fun w:E=>ε*(a w).2.1
 let t:=fun w:E=>σ*(a w).1/ε
 let y:=fun w:E=>P.eval (-(σ*t w)) (c.symm (a w).2.2)
 let uri:=fun w:E=>(-Real.log (r w),y w)
 let orbit:=fun w:E=>e.symm (uri w)
 let X:=originalChargedScaledCorotatingEvent V k Γ Φ ε
 P.eval (σ*T) old∈c.source→l<(e q).1→Γ old*ε∈Ioo (0:ℝ) η→
 t z=T ∧ r z=ε ∧ uri z=e q ∧ orbit z=q ∧ X z=(N.product (T,q)).val ∧
 (∀w:E,HasFDerivAt t ((σ/ε) • axisRead 0) w) ∧ (∀w:E,HasFDerivAt r (ε • axisRead 1) w) ∧
 ∀ᶠ w in 𝓝 z,orbit w∈O ∧ (a w).2.2∈c.target ∧ 0<r w ∧ l < -Real.log (r w) ∧
   (e (orbit w))=uri w ∧ X w=(N.product (t w,orbit w)).val:=by
 intro old ε a c z r t y uri orbit X near late good
 have ep:0<ε:=Real.exp_pos _
 have slots:a z=(σ*ε*T,(1:ℝ),c (P.eval (σ*T) old)):=a.apply_symm_apply _
 have tt:t z=T:=by
   change σ*(a z).1/ε=T;rw [slots];change σ*(σ*ε*T)/ε=T
   calc σ*(σ*ε*T)/ε=σ^2*(ε*T)/ε:=by ring
        _=T:=by rw [sg,one_mul];field_simp
 have rr:r z=ε:=by change ε*(a z).2.1=ε;rw [slots];exact mul_one _
 have yy:y z=old:=by change P.eval (-(σ*t z)) (c.symm (a z).2.2)=old;rw [tt,slots];change P.eval (-(σ*T)) (c.symm (c (P.eval (σ*T) old)))=old;rw [c.left_inv near,←P.add,neg_add_cancel,P.zero]
 have leq:-Real.log ε=(e q).1:=by change -Real.log (Real.exp (-(e q).1))=_;rw [Real.log_exp,neg_neg]
 have uri₀:uri z=e q:=by change (-Real.log (r z),y z)=_;rw [rr,leq,yy]
 have orb₀:orbit z=q:=by change e.symm (uri z)=q;rw [uri₀,e.left_inv qe]
 have tz:(a z).2.2∈c.target:=by rw [slots];exact c.map_source near
 have row(w:E):HasFDerivAt t ((σ/ε) • axisRead 0) w:=by
   have id:t=fun z:E=>(σ/ε)*(axisRead 0 z):=by funext v;change σ*(axisRead 0 v)/ε=σ/ε*(axisRead 0 v);ring
   rw [id];exact (axisRead 0).hasFDerivAt.const_smul (σ/ε)
 have drow(w:E):HasFDerivAt r (ε • axisRead 1) w:=(axisRead 1).hasFDerivAt.const_smul ε
 have rc:Continuous r:=continuous_iff_continuousAt.2 fun w=>(drow w).continuousAt
 have tc:Continuous t:=continuous_iff_continuousAt.2 fun w=>(row w).continuousAt
 have ac:Continuous (fun w:E=>(a w).2.2):=chargedGaussianAngleProjection.continuous
 have ya:ContinuousAt (fun w:E=>c.symm (a w).2.2) z:=(c.continuousAt_symm tz).comp (f:=fun w:E=>(a w).2.2) ac.continuousAt
 have arg:ContinuousAt (fun w:E=>(-(σ*t w),c.symm (a w).2.2)) z:=(((continuous_const (y:=σ)).mul tc).neg.continuousAt).prodMk ya
 have yc:ContinuousAt y z:=pc.continuousAt.comp (f:=fun w:E=>(-(σ*t w),c.symm (a w).2.2)) arg
 have lc:ContinuousAt (fun w:E=>-Real.log (r w)) z:=(Real.continuousAt_log (rr.symm ▸ ep.ne')).comp rc.continuousAt |>.neg
 have uc:ContinuousAt uri z:=lc.prodMk yc
 have ut:uri z∈e.target:=uri₀.symm ▸ e.map_source qe
 have oc:ContinuousAt orbit z:=(e.continuousAt_symm ut).comp uc
 have val:Γ (y z)*r z∈Ioo (0:ℝ) η:=by rw [yy,rr];exact good
 have gcont:ContinuousAt (fun w:E=>Γ (y w)*r w) z:=(gs.continuousAt.comp yc).mul rc.continuousAt
 have localRead:∀ᶠ w in 𝓝 z,orbit w∈O ∧ (a w).2.2∈c.target ∧ 0<r w ∧ l < -Real.log (r w) ∧
   e (orbit w)=uri w ∧ X w=(N.product (t w,orbit w)).val:=by
   filter_upwards [oc.eventually (oo.mem_nhds (orb₀.symm ▸ qo)),ac.continuousAt.eventually (c.open_target.mem_nhds tz),
     rc.continuousAt (lt_mem_nhds (rr.symm ▸ ep)),lc (lt_mem_nhds (show l < -Real.log (r z) by rwa [rr,leq])),
     uc.eventually (e.open_target.mem_nhds ut),gcont.eventually (isOpen_Ioo.mem_nhds val)] with w orig ang pos deep actual legal
   have redo:P.eval (σ*t w) (y w)=c.symm (a w).2.2:=by change P.eval (σ*t w) (P.eval (-(σ*t w)) _) = _;rw [←P.add,add_neg_cancel,P.zero]
   have source:P.eval (σ*t w) (y w)∈c.source:=redo.symm ▸ c.map_target ang
   have ct:σ*ε*t w=(a w).1:=by
     calc σ*ε*t w=σ^2*(a w).1:=by dsimp only [t];field_simp [ep.ne'] <;> ring
          _=(a w).1:=by rw [sg,one_mul]
   have result:=c30rTod5_the_actual_extreme_end_clock_reads_the_same_original_scaled_spacetime_at_every_real_time N e V Γ Φ P σ l η invP invΦ comm flight event k ε (a w).2.1 pos (t w) (y w) source deep legal
   change (N.product (t w,orbit w)).val=X (a.symm (σ*ε*t w,(a w).2.1,c (P.eval (σ*t w) (y w)))) at result
   rw [ct,redo,c.right_inv ang] at result
   exact ⟨orig,ang,pos,deep,e.right_inv actual,by simpa only [Prod.mk.eta,a.symm_apply_apply] using result.symm⟩
 have atpoint:=Filter.Eventually.self_of_nhds localRead
 have atX:X z=(N.product (t z,orbit z)).val:=atpoint.2.2.2.2.2
 rw [tt,orb₀] at atX
 exact ⟨tt,rr,uri₀,orb₀,atX,row,drow,localRead⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_retained_degenerate_point_on_its_original_material_orbit_has_a_true_open_unit_ratio_four_dimensional_reader_in_the_same_unmodified_region_at_every_unbounded_stationary_time
