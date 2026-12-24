import C30RSeatEndsTheActualCompactMarkedBodyOwnsOneObserverWhoseTwoReadingsAreUsedByItsTrueZeroSectionInverse
import C30RSeatEndsTheTrueFiniteLogarithmicCylinderSimultaneouslySuppliesItsOriginalFlightsJointContinuityAndPhysicalTimelikeVelocitiesR5
import C30RSeatEndsTheActualCompactMaterialLogarithmicCylinderStaysStrictlyChronologicallyOrderedForEveryRealHeightAndMeetsEvenTheClosureOfTheOriginalSectionAtMostOnce
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
/-- The normal frame is already specified: this uses precisely its
observed two legs, not a second choice of observer on the compact set. -/
theorem a_compact_selection_of_the_same_observed_original_normal_legs_supplies_its_own_uniform_true_flights_and_physical_future_log_segments_over_every_fixed_bounded_strip
 (H:ClassificationInput (M:=M) (S:=S))(K:Set H.originalPhysicalSeparatedDoubleSurface)(kc:IsCompact K)
 (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
 (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(reads:∀m∈K,SameOriginalMaterialObserverLegReading H B h m)
 (l u:ℝ):
 let X:=H.originalPhysicalSeparatedDoubleSurface;let q:=fun m:X=>m.val.point
 let phase:=originalCornerNormalPhase q (fun m=>(B m).gaugedOutgoing (h m)) (fun m=>(B m).gaugedIncoming (h m))
 let J:=fun (r t:ℝ)(m:X)=>H.actualExpBase (phase m (r*Real.exp t) (r*Real.exp (-t)))
 ∃δ>0,∀r∈Ioo (0:ℝ) δ,∀m∈K,
   (∀t∈Icc l u,(∃p,H.Flight 1 (phase m (r*Real.exp t) (r*Real.exp (-t))) p) ∧ J r t m∈H.outside) ∧
   ∀s t:ℝ,l≤s→s<t→t≤u→Chronological H.g H.timeDirection (J r s m) (J r t m):=by
 classical
 intro X q phase J
 let C:=↥K
 letI :CompactSpace C:=isCompact_iff_compactSpace.mp kc
 let Good:=fun (z:ℝ×C)=>0<z.1→∀t∈Icc l u,
   (∃v,H.Flight 1 (phase z.2.val (z.1*Real.exp t) (z.1*Real.exp (-t))) v) ∧ J z.1 t z.2.val∈H.outside ∧
   MDifferentiableAt RModel STModel (fun s:ℝ=>J z.1 s z.2.val) t ∧
   FutureTimelike H.g H.timeDirection (J z.1 t z.2.val) (velocity (fun s:ℝ=>J z.1 s z.2.val) t)
 have localData(m:C):∀ᶠ z:ℝ×C in 𝓝 (0,m),Good z:=by
   let A:=B m.val;let p:=q m.val;let e:=extChartAt STModel p
   let Y:=OriginalCornerTransversePlane A.room.axis;let Q:=A.room.actualAngularLipImmersion
   let η:=fun z:C=>A.room.actualDoubleAngle (q z.val)
   let col:=fun (i:Bool)(y:Y)=>fderiv ℝ (e∘(A.foot i).flow) (y,0) ((0,1):Y×ℝ)
   obtain ⟨a,b,da,db,ap,bp,center,reader,frame⟩:=reads m.val m.property
   let E:=ℝ×ℝ×Y
   let Φ:=fun z:E=>(Q z.2.2,chartBackward p (Q z.2.2) (z.1 • col true z.2.2+z.2.1 • col false z.2.2))
   let Z:=fun (r:ℝ)(w:ℝ×Y)=>(r*(a w.2*Real.exp w.1),r*(b w.2*Real.exp (-w.1)),w.2)
   let G:=fun (r:ℝ)(w:ℝ×Y)=>H.actualExpBase (Φ (Z r w))
   have ηc:ContinuousAt η m:=reader.comp continuous_subtype_val.continuousAt
   let loc:=fun z:ℝ×C=>(z.1,η z.2)
   have lc:ContinuousAt loc (0,m):=continuousAt_fst.prodMk (ContinuousAt.comp (f:=(Prod.snd:ℝ×C→C)) (g:=η) ηc (continuousAt_snd (p:=((0:ℝ),m))))
   have l0:loc (0,m)=0:=Prod.ext rfl center
   have go:Tendsto loc (𝓝 ((0:ℝ),m)) (𝓝 0):=l0 ▸ lc.tendsto
   have equal:∀ᶠ y:C in 𝓝 m,∀r t:ℝ,phase y.val (r*Real.exp t) (r*Real.exp (-t))=Φ (Z r (t,η y)):=by
     filter_upwards [(continuous_subtype_val.tendsto m).eventually frame] with y eq
     intro r t
     have q':=eq (r*Real.exp t) (r*Real.exp (-t))
     change phase y.val (r*Real.exp t) (r*Real.exp (-t))=(Q (η y),chartBackward p (Q (η y))
       ((r*Real.exp t) • (a (η y) • col true (η y))+(r*Real.exp (-t)) • (b (η y) • col false (η y)))) at q'
     rw [q']
     change (_,_)=(_,chartBackward p (Q (η y)) ((r*(a (η y)*Real.exp t)) • col true (η y)+(r*(b (η y)*Real.exp (-t))) • col false (η y)))
     rw [smul_smul,smul_smul,show r*Real.exp t*a (η y)=r*(a (η y)*Real.exp t) by ring,
       show r*Real.exp (-t)*b (η y)=r*(b (η y)*Real.exp (-t)) by ring]
   have strip:=on_every_compact_logarithmic_time_strip_the_actual_native_double_exponential_owns_its_original_flights_joint_continuity_and_genuinely_future_timelike_clock_in_spacetime A a b da db ap bp (Icc l u) isCompact_Icc
   have yp:Tendsto (Prod.snd:ℝ×C→C) (𝓝 ((0:ℝ),m)) (𝓝 m):=continuous_snd.tendsto _
   filter_upwards [go.eventually strip,yp.eventually equal] with z stmt eq
   intro pos t ht
   obtain ⟨fly,ext,_,md,ft⟩:=stmt pos t ht
   have j(s:ℝ):J z.1 s z.2.val=G z.1 (s,η z.2):=congrArg H.actualExpBase (eq z.1 s)
   have curve:(fun s:ℝ=>J z.1 s z.2.val)=(fun s:ℝ=>G z.1 (s,η z.2)):=funext j
   have actualFlight:∃v,H.Flight 1 (phase z.2.val (z.1*Real.exp t) (z.1*Real.exp (-t))) v:=by rw [eq z.1 t];exact fly
   have actualExt:J z.1 t z.2.val∈H.outside:=by rw [j t];exact A.inside ext
   refine ⟨actualFlight,actualExt,curve.symm ▸ md,?_⟩
   rw [curve,j t];exact ft
 have contain:({0}:Set ℝ)×ˢ(univ:Set C)⊆interior {z|Good z}:=by
   rintro ⟨r,m⟩ ⟨h₀,_⟩
   have eq:r=0:=h₀
   subst r;exact mem_interior_iff_mem_nhds.mpr (localData m)
 obtain ⟨U,V,uo,_,u0,all,box⟩:=generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior contain
 obtain ⟨δ,dp,rad⟩:=Metric.mem_nhds_iff.mp (uo.mem_nhds (u0 (mem_singleton (0:ℝ))))
 refine ⟨δ,dp,?_⟩
 intro r hr m hm
 let x:C:=⟨m,hm⟩
 have ri:r∈U:=rad (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr.1];exact hr.2)
 have good:Good (r,x):=interior_subset (box ⟨ri,all (mem_univ x)⟩)
 refine ⟨fun t ht=>⟨(good hr.1 t ht).1,(good hr.1 t ht).2.1⟩,?_⟩
 intro s t ls st tu
 exact a_genuine_future_timelike_real_logarithmic_subarc_strictly_orders_its_physical_endpoints H (fun v:ℝ=>J r v m) s t st
   (fun v hv=>(good hr.1 v ⟨ls.trans hv.1,hv.2.trans tu⟩).2.2)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_compact_selection_of_the_same_observed_original_normal_legs_supplies_its_own_uniform_true_flights_and_physical_future_log_segments_over_every_fixed_bounded_strip
