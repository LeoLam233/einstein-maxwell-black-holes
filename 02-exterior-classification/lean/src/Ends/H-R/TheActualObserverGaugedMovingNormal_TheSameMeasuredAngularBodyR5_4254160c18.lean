import C30RSeatEndsThePhysicalExponentialItselfHasOneGenuinelyOpenPhaseRoomOfAllOrderRegularityAroundEachZeroVelocityOfItsActualSourceChart
import C30RSeatEndsTheActualCompactMarkedBodyOwnsOneObserverWhoseTwoReadingsAreUsedByItsTrueZeroSectionInverse
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "L" => (ModelWithCorners.prod I₂ I₂)
local notation "E" => SpaceTimeModel
variable {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]

private theorem the_native_phase_transition_is_smooth_to_every_order_on_its_true_written_overlap
 (H:ClassificationInput (M:=M) (S:=S))(p q:M){v:GeodesicState}
 (hp:v.1∈(extChartAt STModel p).target)(hq:(phaseOut p v).1∈(extChartAt STModel q).source):
 ContDiffAt ℝ ∞ (stateMap (H.rechart p q)) v:=by
 let e:=extChartAt STModel p
 have hh:H.flow.eval 0 (e.symm v.1)∈(extChartAt STModel q).source:=by rw [H.flow.zero];exact hq
 have h₁:ContMDiffAt STModel STModel ∞ e.symm v.1:=(contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hp)
 have h₂:ContMDiffAt STModel STModel ∞ (H.flow.eval 0 ∘ e.symm) v.1:=(H.metric_stationary 0).1.contMDiffAt.comp _ h₁
 have h₃:ContMDiffAt STModel STModel ∞ (extChartAt STModel q) (H.flow.eval 0 (e.symm v.1)):=contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hh)
 have F:ContDiffAt ℝ ∞ (H.rechart p q) v.1:=(h₃.comp v.1 h₂).contDiffAt
 have D:ContDiffAt ℝ ∞ (fderiv ℝ (H.rechart p q)) v.1:=F.fderiv_right (by simp)
 exact (F.comp v contDiffAt_fst).prodMk ((D.comp v contDiffAt_fst).clm_apply contDiffAt_snd)

/-- Read the two actual (not postulated smooth) gauged axes in any
physical chart containing this base point, even if the fibre coefficients
are nonzero. The gauge comparison uses only the genuine local observation
at the current mark; no open all-orders neighbourhood is inferred from
a pointwise infinite jet. -/
theorem the_true_moving_phase_of_the_given_two_gauged_original_legs_is_smooth_at_any_amplitude_in_every_entered_native_phase_chart
 (H:ClassificationInput (M:=M) (S:=S))
 (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(h:H.originalPhysicalSeparatedDoubleSurface→ℝ)
 (tag:C→H.originalPhysicalSeparatedDoubleSurface)(x:C)(tc:ContinuousAt tag x)
 (qs:ContMDiffAt I₂ STModel ∞ (fun y:C=>(tag y).val.point) x)
 (obs:SameOriginalMaterialObserverLegReading H B h (tag x))(n:Ω)(p:M)(hp:(tag x).val.point∈(extChartAt STModel p).source):
 let q:=fun x:H.originalPhysicalSeparatedDoubleSurface=>x.val.point
 let f:=fun z:Ω×C=>originalCornerNormalPhase q (fun m=>(B m).gaugedOutgoing (h m)) (fun m=>(B m).gaugedIncoming (h m)) (tag z.2) z.1.1 z.1.2
 ContMDiffAt L 𝓘(ℝ,GeodesicState) ∞ (phaseIn p ∘ f) (n,x):=by
 classical
 intro q f
 let m:=tag x;let A:=B m;let p₀:=q m;let e:=extChartAt STModel p₀
 let Y:=OriginalCornerTransversePlane A.room.axis
 let Q:=A.room.actualAngularLipImmersion
 let β:=fun y:C=>A.room.actualDoubleAngle (q (tag y))
 let k:=fun (d:Bool)(y:Y)=>fderiv ℝ (e∘(A.foot d).flow) (y,0) ((0,1):Y×ℝ)
 obtain ⟨a,b,sa,sb,_,_,zero,_,law⟩:=obs
 have b0:β x=0:=zero
 obtain ⟨_,_,_,φ⟩:=A.room.the_true_common_lip_and_its_native_physical_angular_projection_are_smooth_reciprocal_readers_of_exactly_the_selected_double_stratum A.side A.sideRead
 have proj:ContMDiffAt STModel 𝓘(ℝ,Y) ∞ A.room.actualDoubleAngle (q m):=φ.self_of_nhds.1
 have βs:ContMDiffAt I₂ 𝓘(ℝ,Y) ∞ β x:=by
   change ContMDiffAt I₂ 𝓘(ℝ,Y) ∞ (A.room.actualDoubleAngle∘(fun y:C=>q (tag y))) x
   exact proj.comp x qs
 have fam:=A.both_of_the_original_registered_foot_flows_and_the_common_lip_give_an_invertible_smooth_four_column_normal_frame_on_a_true_angular_neighbourhood.self_of_nhds
 have c₀(d:Bool):ContDiffAt ℝ ∞ (k d) 0:=(fam.2.2.1 d).1
 let z:Ω×C:=(n,x)
 let qq:=fun w:Ω×C=>q (tag w.2)
 have qa:ContMDiffAt I₂ STModel ∞ (fun y:C=>q (tag y)) x:=qs
 have zz:ContMDiffAt L I₂ ∞ (Prod.snd:Ω×C→C) z:=contMDiffAt_snd
 have jq:=qa.comp z zz
 have qqs:ContMDiffAt L STModel ∞ qq z:=jq
 have s₀:qq z∈e.source:=mem_extChartAt_source p₀
 have e₀:ContMDiffAt STModel STModel ∞ e (qq z):=contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using s₀)
 have written:ContMDiffAt L STModel ∞ (e∘qq) z:=e₀.comp z qqs
 let η:=fun w:Ω×C=>β w.2
 have ηs:ContMDiffAt L 𝓘(ℝ,Y) ∞ η z:=by
   have jη:=βs.comp z zz
   exact jη
 have η0:η z=0:=b0
 have vec₁:ContMDiffAt 𝓘(ℝ,Y) STModel ∞ (fun y:Y=>a y • k true y) (η z):=by rw [η0];exact contMDiffAt_iff_contDiffAt.mpr (sa.smul (c₀ true))
 have vec₂:ContMDiffAt 𝓘(ℝ,Y) STModel ∞ (fun y:Y=>b y • k false y) (η z):=by rw [η0];exact contMDiffAt_iff_contDiffAt.mpr (sb.smul (c₀ false))
 have u:ContMDiffAt L RModel ∞ (fun w:Ω×C=>w.1.1) z:=(contMDiff_iff_contDiff.mpr (contDiff_fst:ContDiff ℝ ∞ (Prod.fst:Ω→ℝ))).comp contMDiff_fst |>.contMDiffAt
 have v:ContMDiffAt L RModel ∞ (fun w:Ω×C=>w.1.2) z:=(contMDiff_iff_contDiff.mpr (contDiff_snd:ContDiff ℝ ∞ (Prod.snd:Ω→ℝ))).comp contMDiff_fst |>.contMDiffAt
 let vel:=fun w:Ω×C=>w.1.1 • (a (η w) • k true (η w))+w.1.2 • (b (η w) • k false (η w))
 have velS:ContMDiffAt L STModel ∞ vel z:=(u.smul (vec₁.comp z ηs)).add (v.smul (vec₂.comp z ηs))
 have in₀:∀ᶠ w in 𝓝 z,qq w∈e.source:=qqs.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p₀).mem_nhds s₀)
 have in₁:∀ᶠ w in 𝓝 z,qq w∈(extChartAt STModel p).source:=qqs.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hp)
 have rt:Tendsto (fun w:Ω×C=>tag w.2) (𝓝 z) (𝓝 m):=(tc.comp continuousAt_snd).tendsto
 have read:phaseIn p₀∘f=ᶠ[𝓝 z] (fun w:Ω×C=>(e (qq w),vel w)):=by
   filter_upwards [rt.eventually law,in₀] with w hw src
   have actual:=hw w.1.1 w.1.2
   have eq:qq w=Q (η w):=congrArg Prod.fst actual
   have good:Q (η w)∈e.source:=eq ▸ src
   change phaseIn p₀ (f w)=(e (qq w),vel w)
   rw [show f w=(Q (η w),chartBackward p₀ (Q (η w)) (vel w)) from actual,eq]
   exact Prod.ext rfl (chartForward_backward p₀ (Q (η w)) good _)
 have orig:ContMDiffAt L 𝓘(ℝ,GeodesicState) ∞ (phaseIn p₀∘f) z:=
   ((contMDiffAt_prod_module_iff _).2 ⟨written,velS⟩).congr_of_eventuallyEq read
 have hc:(phaseOut p₀ (phaseIn p₀ (f z))).1∈(extChartAt STModel p).source:=by rw [phaseOut_in p₀ s₀];exact hp
 have tr:ContMDiffAt 𝓘(ℝ,GeodesicState) 𝓘(ℝ,GeodesicState) ∞ (stateMap (H.rechart p₀ p)) (phaseIn p₀ (f z)):=
   contMDiffAt_iff_contDiffAt.mpr (the_native_phase_transition_is_smooth_to_every_order_on_its_true_written_overlap H p₀ p (e.map_source s₀) hc)
 apply (tr.comp z orig).congr_of_eventuallyEq
 filter_upwards [in₀,in₁] with w hw₀ hw₁
 exact (H.rechart_state (z:=f w) hw₀ hw₁).symm

/-- The open set is obtained from the actual physical spray. Its width
is controlled near the zero section in BOTH amplitudes and in the native
angle. No separate choices of radii for each differentiation order. -/
theorem the_same_material_exponential_is_smooth_on_a_genuinely_open_four_dimensional_neighbourhood_of_each_middle_zero
 (H:ClassificationInput (M:=M) (S:=S))(B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
 (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(O:Set C)(oo:IsOpen O)
 (tag:C→H.originalPhysicalSeparatedDoubleSurface)
 (hyp:∀y∈O,ContinuousAt tag y ∧ ContMDiffAt I₂ STModel ∞ (fun z:C=>(tag z).val.point) y ∧ SameOriginalMaterialObserverLegReading H B h (tag y)):
 let q:=fun x:H.originalPhysicalSeparatedDoubleSurface=>x.val.point
 let f:=fun z:Ω×C=>originalCornerNormalPhase q (fun m=>(B m).gaugedOutgoing (h m)) (fun m=>(B m).gaugedIncoming (h m)) (tag z.2) z.1.1 z.1.2
 ∀x∈O,∀ᶠ z:Ω×C in 𝓝 (0,x),ContMDiffAt L STModel ∞ (H.actualExpBase∘f) z:=by
 intro q f x xO
 let z₀:Ω×C:=(0,x)
 let p:=q (tag x);let e:=extChartAt STModel p
 obtain ⟨U,uo,init,F,law⟩:=the_actual_original_exponential_is_written_by_one_jointly_smooth_map_on_an_open_set_of_real_phases_containing_each_zero_launch H p (e p) (e.map_source (mem_extChartAt_source p))
 have orig:phaseIn p (f z₀)=(e p,0):=by
   have vv:(0:ℝ) • (B (tag x)).gaugedOutgoing (h (tag x))+(0:ℝ) • (B (tag x)).gaugedIncoming (h (tag x))=(0:E):=by simp only [zero_smul,add_zero]
   have ph:f z₀=(p,(0:E)):=Prod.ext rfl vv
   rw [ph];exact Prod.ext rfl (map_zero (chartForward p p))
 have smooth₀:=the_true_moving_phase_of_the_given_two_gauged_original_legs_is_smooth_at_any_amplitude_in_every_entered_native_phase_chart H B h tag x (hyp x xO).1 (hyp x xO).2.1 (hyp x xO).2.2 0 p (mem_extChartAt_source p)
 have ent₀:phaseIn p (f z₀)∈U:=by rw [orig];exact init
 have cs₀:ContinuousAt (phaseIn p∘f) z₀:=smooth₀.continuousAt
 have entered:∀ᶠ z in 𝓝 z₀,phaseIn p (f z)∈U:=cs₀.preimage_mem_nhds (uo.mem_nhds ent₀)
 have mo:∀ᶠ z:Ω×C in 𝓝 z₀,z.2∈O:=continuous_snd.continuousAt.preimage_mem_nhds (oo.mem_nhds xO)
 have c₀:ContinuousAt (fun z:Ω×C=>q (tag z.2)) z₀:=by
   have c₁:ContinuousAt (fun y:C=>q (tag y)) x:=(hyp x xO).2.1.continuousAt
   have inner:ContinuousAt (Prod.snd:Ω×C→C) z₀:=continuousAt_snd
   have out:=c₁.comp inner
   exact out
 have pq:∀ᶠ z:Ω×C in 𝓝 z₀,q (tag z.2)∈e.source:=c₀.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p))
 filter_upwards [entered,mo,pq] with z zu zo zp
 have s:=the_true_moving_phase_of_the_given_two_gauged_original_legs_is_smooth_at_any_amplitude_in_every_entered_native_phase_chart H B h tag z.2 (hyp z.2 zo).1 (hyp z.2 zo).2.1 (hyp z.2 zo).2.2 z.1 p zp
 have c:ContinuousAt (fun w:Ω×C=>q (tag w.2)) z:=by
   have c₁:ContinuousAt (fun y:C=>q (tag y)) z.2:=(hyp z.2 zo).2.1.continuousAt
   have inner:ContinuousAt (Prod.snd:Ω×C→C) z:=continuousAt_snd
   have co:=c₁.comp inner
   exact co
 have rm:=law (phaseIn p (f z)) zu
 have eS:ContMDiffAt STModel STModel ∞ e.symm (F (phaseIn p (f z))):=(contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds rm.2.1)
 have FS:ContMDiffAt 𝓘(ℝ,GeodesicState) STModel ∞ F (phaseIn p (f z)):=contMDiffAt_iff_contDiffAt.mpr rm.2.2.2
 apply (eS.comp z (FS.comp z s)).congr_of_eventuallyEq
 filter_upwards [c.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds zp),s.continuousAt.preimage_mem_nhds (uo.mem_nhds zu)] with t ht hit
 change H.actualExpBase (f t)=e.symm (F (phaseIn p (f t)))
 exact (congrArg H.actualExpBase (phaseOut_in p (z:=f t) ht)).symm.trans (law _ hit).2.2.1
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_true_moving_phase_of_the_given_two_gauged_original_legs_is_smooth_at_any_amplitude_in_every_entered_native_phase_chart
#print axioms EMClassification.C30RSeatEnds.the_same_material_exponential_is_smooth_on_a_genuinely_open_four_dimensional_neighbourhood_of_each_middle_zero
