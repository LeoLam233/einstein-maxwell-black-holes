import C30RTod6OneTrueMarkedPositiveGravityEndPaysAnActualCompactnessBookEntryIncludingItsOwnSignedLimitGraphAndOriginalMeasureAtEveryPhysicalParameter
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology ClassificationInput Tod4 WedgeEdge Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform Tod3.StationaryRicci Tod3.SpinWeak Tod3.SpinClifford
open TopologicalSpace Metric ContinuousLinearMap
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "V"=>SpaceModel
local notation "E"=>SpaceTimeModel
local notation "Ω"=>(ℝ×ℝ)
local notation "I₀"=>Icc (0:ℝ) 1

private theorem actual_rulers_and_event_are_jointly_continuous:Continuous c30rTod6RulerAngleEvent:=by
 change Continuous (fun q:(ℝ×ℝ)×(E×Ω)=>(c30rTod6PhysicalNullRelabel q.1.1 q.1.2 q.2.1,q.2.2))
 apply Continuous.prodMk _ (continuous_snd.comp continuous_snd)
 simp only [c30rTod6PhysicalNullRelabel,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
   ContinuousLinearMap.smulRight_apply]
 fun_prop

/-- Compact positive ruler pairs merely change the units; an actual shared ball
of regular events and angular derivatives is still inside the physical room and
in the very same positive pressure chamber for all of them. -/

private theorem c30rTod6_compact_parameter_contains_a_common_metric_ball
 {α β:Type*}[TopologicalSpace α][PseudoMetricSpace β](K:Set α)(x:β)(tubeSet:Set (α×β))
 (kc:IsCompact K)(vo:IsOpen tubeSet)(atx:∀t∈K,(t,x)∈tubeSet):
 ∃r>0,∀t∈K,∀y∈Metric.ball x r,(t,y)∈tubeSet:=by
 have xcompact:IsCompact ({x}:Set β):=isCompact_singleton
 have incl:K×ˢ({x}:Set β)⊆tubeSet:=by
   rintro ⟨t,y⟩ ⟨tk,yx⟩
   have e:y=x:=Set.mem_singleton_iff.mp yx
   rw [e]
   exact atx t tk
 obtain ⟨T,W,_,wo,KT,xW,TW⟩:=generalized_tube_lemma kc xcompact vo incl
 have hx:x∈W:=xW (Set.mem_singleton x)
 obtain ⟨r,rp,br⟩:=Metric.mem_nhds_iff.mp (wo.mem_nhds hx)
 refine ⟨r,rp,?_⟩
 intro t tk y yb
 exact TW (show (t,y)∈T×ˢW from ⟨KT tk,br yb⟩)

private theorem c30rTod6_ruler_fixes_its_center_at_zero_angular_derivative
 (t:ℝ×ℝ)(p:E)(p0:p 0=0)(p1:p 1=0):
 c30rTod6RulerAngleEvent (t,(p,(0:Ω)))=(p,(0:Ω)):=by
 apply Prod.ext
 · change c30rTod6PhysicalNullRelabel t.1 t.2 p=p
   exact c30rTod6_true_positive_units_fix_angular_zero t.1 t.2 p p0 p1
 · rfl

private theorem actual_rulers_keep_one_uniform_signed_event_ball
 (p:E)(p0:p 0=0)(p1:p 1=0)(U:Opens E)(pu:p∈U)(Z:Opens (E×Ω))(pz:(p,(0:Ω))∈Z)
 (lo hi:ℝ):
 ∃r>0,∀μ∈Icc lo hi,∀ν∈Icc lo hi,∀z:E,∀b:Ω,(z,b)∈ball (p,0) r→
 c30rTod6PhysicalNullRelabel μ ν z∈U ∧ (c30rTod6PhysicalNullRelabel μ ν z,b)∈Z:=by
 let K:Set (ℝ×ℝ):=Icc lo hi×ˢIcc lo hi
 let O:Set (E×Ω):=Prod.fst ⁻¹' (U:Set E) ∩ (Z:Set (E×Ω))
 let tubeSet:Set ((ℝ×ℝ)×(E×Ω)):=c30rTod6RulerAngleEvent ⁻¹' O
 have ko:IsCompact K:=isCompact_Icc.prod isCompact_Icc
 have oo:IsOpen O:=(U.isOpen.preimage continuous_fst).inter Z.isOpen
 have vo:IsOpen tubeSet:=oo.preimage actual_rulers_and_event_are_jointly_continuous
 have hCenter:(p,(0:Ω))∈O:=⟨pu,pz⟩
 have atx(t:ℝ×ℝ)(_ht:t∈K):(t,(p,(0:Ω)))∈tubeSet:=by
   change c30rTod6RulerAngleEvent (t,(p,(0:Ω)))∈O
   rw [c30rTod6_ruler_fixes_its_center_at_zero_angular_derivative t p p0 p1]
   exact hCenter
 obtain ⟨r,rp,ballV⟩:=c30rTod6_compact_parameter_contains_a_common_metric_ball K (p,(0:Ω)) tubeSet ko vo atx
 refine ⟨r,rp,?_⟩
 intro μ hm ν hn z b zb
 have tK:(μ,ν)∈K:=⟨hm,hn⟩
 have here:((μ,ν),(z,b))∈tubeSet:=ballV (μ,ν) tK (z,b) zb
 change c30rTod6PhysicalNullRelabel μ ν z∈U ∧ (c30rTod6PhysicalNullRelabel μ ν z,b)∈Z at here
 exact here


private theorem chooseOriginalEventsInsideAllActualRulerPulls (lo hi:ℝ)(p:E)(p₀:p 0=0)(p₁:p 1=0)
 (U:Opens E)(here:p∈U):
 ∃r>0,∀μ∈Icc lo hi,∀ν∈Icc lo hi,MapsTo (c30rTod6PhysicalNullRelabel μ ν) (ball p r) U:=by
 let whole:Opens (E×Ω):=⊤
 obtain ⟨r,rp,fits⟩:=actual_rulers_keep_one_uniform_signed_event_ball p p₀ p₁ U here whole (show (p,(0:Ω))∈whole from Set.mem_univ _) lo hi
 refine ⟨r,rp,?_⟩;intro μ hm ν hn z zb
 have zb':(z,(0:Ω))∈ball (p,(0:Ω)) r:=by simpa [Metric.mem_ball,Prod.dist_eq] using zb
 exact (fits μ hm ν hn z (0:Ω) zb').1

/-- The original closed-parameter PDE coefficient chamber restricts to any true open room containing its physical axis point.  All positive rulers are kept simultaneously on the same smaller convex jet domain. -/
theorem c30rTod6_the_true_native_full_jet_chamber_on_the_same_physical_angular_axis_restricts_to_every_open_room_containing_its_genuine_fixed_event
 (G:ℝ→Cov2)(p:E)(p₀:p 0=0)(p₁:p 1=0)(U U':Opens E)(pu:p∈U')
 (native:c30rTod6NativeFullCoefficientChamber G p U):
 c30rTod6NativeFullCoefficientChamber G p U':=by
 intro lo hi k lp lr kn k1
 obtain ⟨a,ap,O,cv,contains,cost⟩:=native lo hi k lp lr kn k1
 obtain ⟨r,rp,into⟩:=chooseOriginalEventsInsideAllActualRulerPulls lo hi p p₀ p₁ U' pu
 let L:ActualGraphFullJet→L[ℝ]E:=(ContinuousLinearMap.fst ℝ E Ω).comp c30rTod6NativeJetEventAndAngularSlopes
 have read(J:ActualGraphFullJet):L J=actualGraphNativeFullJetEvent J:=rfl
 let T:Opens ActualGraphFullJet:=⟨(O:Set ActualGraphFullJet)∩L ⁻¹' ball p r,O.isOpen.inter (isOpen_ball.preimage L.continuous)⟩
 have sub:(T:Set ActualGraphFullJet)⊆O:=fun _ h=>h.1
 refine ⟨a,ap,T,cv.inter ((convex_ball p r).linear_preimage L.toLinearMap),?_,?_⟩
 · intro J hj e₁ e₂ bd
   refine ⟨contains J hj e₁ e₂ bd,?_⟩
   change L J∈ball p r;rw [read,hj];exact mem_ball_self rp
 · intro s hs μ hm ν hn F B
   obtain ⟨_,pos,flux,src⟩:=cost s hs μ hm ν hn
   refine ⟨?_,fun J j=>pos J (sub j),fun i=>(flux i).mono sub,src.mono sub⟩
   intro J j
   have q:L J∈ball p r:=j.2
   rw [read] at q
   exact into μ hm ν hn q

private theorem physicalWedgeOnTheSameNewRoom (G H:ℝ→Cov2)(μ ν:ℝ)(p:E)(p₀:p 0=0)(p₁:p 1=0)
 (U O:Opens E)(po:p∈O)(old:C30RTod6ClosedRegularWedge G H μ ν p U):
 C30RTod6ClosedRegularWedge G H μ ν p O:=by
 let F:=c30rTod6PhysicalNullRelabel μ ν
 obtain ⟨A,pa,_,smooth,active⟩:=old
 let W:Opens E:=⟨(A:Set E)∩F ⁻¹' (O:Set E),A.isOpen.inter (O.isOpen.preimage F.continuous)⟩
 have sub:(W:Set E)⊆A:=fun _ h=>h.1
 have fp:F p=p:=c30rTod6_true_positive_units_fix_angular_zero μ ν p p₀ p₁
 have pw:p∈W:=⟨pa,show F p∈O from fp.symm ▸ po⟩
 refine ⟨W,pw,fun _ h=>h.2,?_,?_⟩
 · intro i j
   exact (smooth i j).mono (fun _ h=>sub h)
 · intro s hs
   exact ⟨(active s hs).1,fun z hz=>(active s hs).2 z (sub hz)⟩

private theorem truePhysicalEntryOnThisChosenRoom
 (Q H:ℝ→Cov2)(U:Opens E)(z:V)(z0:z 0=0)(μ ν:ℝ)(mp:0<μ)(np:0<ν)
 (wedge:C30RTod6ClosedRegularWedge Q H μ ν (actualAxisRepack.symm (0,z)) U)
 (native:c30rTod6NativeFullCoefficientChamber Q (actualAxisRepack.symm (0,z)) U)
 (reflection:∀s∈I₀,actualGraphFaceMetricPull (Q s)=Q s):
 c30rTod6TheActualFiniteEndOwnsItsPhysicalCompactnessEntry Q H U z μ ν:=by
 let B:=fun s=>actualCoordinatePull (c30rTod6PhysicalNullRelabel μ ν) (Q s)
 intro d k m dp kn kt mp₀ L c cc t f g a tp fp gp ap
 obtain ⟨W,here,data,b,bp,bd,r,rp,rb,price,pr,graphs⟩:=
   c30rTod6_the_lorentz_and_true_jet_rooms_of_the_same_physical_wedge_pay_the_actual_reflected_limit_its_entire_half_graph_directly_from_its_measured_positive_maximal_geometry Q H U z z0 μ ν mp np wedge native reflection d k m dp kn kt mp₀ L
 obtain ⟨domain,joint,room⟩:=data
 have pre:(fun q:ℝ×E=>(c30rTod6ClosedPhysicalClock q.1,q.2)) ⁻¹' (I₀×ˢ(W:Set E))=
    Prod.snd ⁻¹' (W:Set E):=by
   ext q
   change (c30rTod6ClosedPhysicalClock q.1 ∈ I₀ ∧ q.2∈W) ↔ q.2∈W
   exact ⟨And.right,fun h=>⟨c30rTod6_the_actual_closed_deformation_parameter_has_a_continuous_exact_lift_through_one_smooth_open_real_clock.2.1 q.1,h⟩⟩
 let A:C30RTod6OneClosedPhysicalRimRoom:={
   G:=B,U:=I₀×ˢ(W:Set E),openU:=by rw [pre];exact W.isOpen.preimage continuous_snd
   smooth:=by intro i j;rw [pre];exact joint i j
   det:=fun q h hh=>((room q.1 hh).2 q.2 h.2).1
   sym:=fun q h hh=>((room q.1 hh).2 q.2 h.2).2.2.2.1
   lor:=fun q h hh=>((room q.1 hh).2 q.2 h.2).2.2.2.2.1
   c:=c,cc:=cc,z:=z,seam:=z0,here:=⟨cc,here⟩
   time:=((room c cc).2 _ here).2.1
   d:=r,m:=price,slope:=max (L:ℝ) k,L:=L,radpos:=rp,pressure:=pr
   boost:=t,factor:=f,gravity:=g,spin:=a,boostnon:=tp,factornon:=fp,gravnon:=gp,spinnon:=ap}
 refine ⟨W,A,here,⟨domain,joint,room⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,b,bp,bd,rb,?_⟩
 exact graphs

/-- One may choose the *actual* price room first, with no requirement that the old material chart had bounded angular generator or scale on its entire original domain.  The signed field, native flux and lower source, Lorentz room and ability to extend actual graphs are all inherited together. -/
theorem c30rTod6_the_same_actual_signed_finite_end_metric_keeps_its_complete_closed_parameter_compactness_entry_after_restricting_to_any_true_open_physical_price_neighbourhood
 (G H:ℝ→Cov2)(U O:Opens E)(z:V)(seam:z 0=0)(μ ν:ℝ)(mp:0<μ)(np:0<ν)
 (hit:actualAxisRepack.symm (0,z)∈O)(wedge:C30RTod6ClosedRegularWedge G H μ ν (actualAxisRepack.symm (0,z)) U)
 (native:c30rTod6NativeFullCoefficientChamber G (actualAxisRepack.symm (0,z)) U)
 (reflection:∀s∈I₀,actualGraphFaceMetricPull (G s)=G s):
 c30rTod6TheActualFiniteEndOwnsItsPhysicalCompactnessEntry G H O z μ ν:=by
 let p:=actualAxisRepack.symm (0,z)
 have coords:=c30rLead14_actualAxisRepack_symm_reads_all_slots ((0:ℝ),z)
 have p0:p 0=0:=coords.1
 have p1:p 1=0:=(coords.2 0).trans seam
 exact truePhysicalEntryOnThisChosenRoom G H O z seam μ ν mp np
   (physicalWedgeOnTheSameNewRoom G H μ ν p p0 p1 U O hit wedge)
   (c30rTod6_the_true_native_full_jet_chamber_on_the_same_physical_angular_axis_restricts_to_every_open_room_containing_its_genuine_fixed_event G p p0 p1 U O hit native) reflection
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_true_native_full_jet_chamber_on_the_same_physical_angular_axis_restricts_to_every_open_room_containing_its_genuine_fixed_event
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_actual_signed_finite_end_metric_keeps_its_complete_closed_parameter_compactness_entry_after_restricting_to_any_true_open_physical_price_neighbourhood
