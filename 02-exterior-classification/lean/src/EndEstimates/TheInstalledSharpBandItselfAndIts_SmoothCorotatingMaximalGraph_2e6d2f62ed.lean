import C30RTod6TheStationaryEndBarrierFromTheOneFixedRealReferenceRimGivesAUniformSmoothCorotatingHeightOfTheSameTrueSharpSolutionOnEveryRetainedAngularAnnulusWithoutTravelToEachMovingEvent
import C30RTod6EveryBoundedDepthWindowOfOneTrueOriginalEndIsWhollyRetainedAtAllAnglesOutsideAllClosedFillingSwitchesOnEverySufficientlyLateCut
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric ContinuousLinearMap TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford
open scoped Topology BigOperators ContDiff Manifold BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E"=>SpaceTimeModel
local notation "V"=>SpaceModel
local notation "Ω"=>(ℝ×ℝ)
local notation "I₂"=>𝓘(ℝ,Ω)
local notation "PC"=>(RModel.prod I₂)
variable {M S I J:Type*}[TopologicalSpace M][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 [ChartedSpace E M][IsManifold STModel ∞ M][TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}[Fintype I]{Y:I→Type*}[∀i,TopologicalSpace (Y i)]
local notation "Q"=>C30RBase H

/-- The cut, positive copy, spatial atlas, and all sixteen true pullback slots belong to the actual installed filling. One physical end bound then prices its corotating graph throughout every full angular window in the retained core, before the limit or reflection. -/
theorem c30rTod6_every_genuine_retained_angular_annulus_of_one_actual_cofinal_sharp_filling_has_its_own_whole_smooth_corotating_roof_and_physical_graph_event_from_a_single_stationary_end_price
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(a:I→ℝ)
 (targets:∀i,(e i).target=Ioi (a i)×ˢ(univ:Set (Y i)))
 (disj:Pairwise (fun i j=>Disjoint (e i).source (e j).source))
 (i:I)[ChartedSpace Ω (Y i)][IsManifold I₂ ∞ (Y i)](l κ:ℝ)(kp:0<κ)
 (X₀:C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))(phase:C30RTod5ActualCommonCapAngularPhase X₀)
 (travel:C30RTod5ActualOldInnerPhysicalTravel N (e i) l κ X₀ phase)
 (gap:∀q:Q,c30rOriginalF H (N.product (0,q)).val<1):
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 ContMDiffOn PC CutModel ∞ (e i).symm (e i).target →
 ∃b':ℝ,a i<b' ∧ l<b' ∧
 ∀(b c:I→ℝ)(outer:I→Bool)(φ:I→ℝ→ℝ),
 (∀k,b k+1+Real.log 8<c k)→(∀k,StrictAnti (φ k))→(∀k,φ k (b k)=1)→
 ∀(X:C30RTod5SamePhysicalCutRadius e c φ)(L:(ℝ×Ω)≃L[ℝ]V)
   (A:ActualFillingOriginalInteriorAndTerminalCharts (X.radius∘(Subtype.val:c30rTod5SameOriginalCut e c→Q)) Q J Ω)
   (R:C30RTod5ActualSameTruncationShellRoster A L I)(band:Set ℝ)
   (W:C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe A L R band)
   (old:Bool×Q)(terminal:J)(base:c30rTod5SameOriginalCut e c),
   (∀k,R.side k=Subtype.val ⁻¹' (e k).source)→
   (∀k,let g:=(c30rTod5PhysicalDepthGap (outer k) (c k) (b k))⁻¹
       let eps:=c30rTod5OriginalRatioScale (outer k) (c k)
       R.hi k=g*(if outer k then 2*eps else 3*eps/4))→
   let K:=c30rTod5SameOriginalCut e c
   let d:=X.radius∘(Subtype.val:K→Q)
   let D:=ActualFillingDouble d
   let C:=A.closedWrittenDoubleCover.repackNative L
   letI:=C.sameChartedSpace d
   letI:=C.sameDoubleIsManifold d
   let Z:=W.actualWholePhysicalFill old terminal
   ∃P:OpenPartialHomeomorph Q D,
   (∀q,q∈P.source ↔ q∈(e i).source ∧ (e i q).1<b i) ∧
   ∀[T2Space D][PreconnectedSpace D]
     (A':ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A')
     (j:D→C30RTod5SignedFillIndex H J),
     (∀x,A'.chart x=C.chart (j x))→(∀p:K,0<d p→j (actualFillingDoubleIncl d true p)=.inl (true,p.val))→
     (∀s∈band,∀x y,F.G s x y=Z.actualTensor s (j x) y)→
     ∀(s σ:ℝ),s∈band→s∈Icc (0:ℝ) 1→σ^2=1→∀(ref:D)(u:D→ᵇℝ),
     C30RTod5ActualNormalizedSharpZero F ref s u→
     (∀p y,y∈(A'.chart p).target→∃L':E≃L[ℝ]E,∀v w,actualFillingPair4 (F.G s p y) v w=graphMinkowskiPair (L' v) (L' w))→
     ∀(b₀ B:ℝ)(U:Opens V)(depth:V→ℝ)(angle:V→Y i),
     (∀x∈U,max b' b₀<depth x ∧ depth x<b i ∧ ContDiffAt ℝ ∞ depth x ∧ ContMDiffAt 𝓘(ℝ,V) I₂ ∞ angle x)→
     (∀z:D,z.val.2.val∈(e i).source ∧ b₀≤(e i z.val.2.val).1→|u z|≤B)→
     let act:=c30rTod6NativeFiniteClockPhase phase.action phase.ang σ
     let q:=fun (x:V)(t:ℝ)=>(e i).symm (depth x,act.eval (-t) (angle x))
     ∃h:V→ℝ,ContDiffOn ℝ ∞ h U ∧ ∀x∈U,|h x|≤B ∧
       (∀t:ℝ,σ*t=u (P (q x t)) ↔ t=h x) ∧
       ∃hit:q x (h x)∈K,let p:=actualFillingDoubleIncl d true ⟨q x (h x),hit⟩
         σ*h x=u p ∧ (N.product (σ*h x,q x (h x))).val=(N.product (u p,q x (h x))).val:=by
 classical
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 intro es
 obtain ⟨b',ab,lb,solve⟩:=c30rTod6_the_positive_sharp_filling_graphs_uniformly_bounded_on_the_true_stationary_end_have_the_same_smooth_corotating_height_and_unique_physical_graph_event_on_every_retained_angular_window N Qe (e i) (a i) l κ kp (targets i) X₀ phase travel gap es
 refine ⟨b',ab,lb,?_⟩
 intro b c outer φ late anti one X L A R band W old terminal base side scale K d D C Z
 letI:ChartedSpace V D:=C.sameChartedSpace d
 letI:IsManifold CutModel ∞ D:=C.sameDoubleIsManifold d
 obtain ⟨O,descr,keep,past,allAngles⟩:=
    c30rTod6_the_entire_original_angular_window_below_the_true_active_log_cut_is_one_open_unchanged_positive_page_of_this_actual_cofinal_double e a b c outer φ targets disj late anti one X L A R side scale i
 obtain ⟨P,src,copy,_,_,reg⟩:=
    c30rTod6_the_physical_end_tensors_of_one_actual_installed_parameter_band_and_its_prescribed_chart_indices_supply_the_literal_regular_positive_page_and_all_native_metric_reads_simultaneously N Qe e c φ X L A R W side old terminal base O O.isOpen keep (fun q h=>(past q h).1) (by
     intro q h b₁ v hv
     obtain ⟨qs,qr,law⟩:=W.originalMetricAtEachActualOldRoomAndEveryTime old terminal b₁ v q h hv
     exact ⟨qs,qr,law⟩)
 refine ⟨P,?_,?_⟩
 · intro q;rw [src];exact descr q
 intro _ _ A' F j charts tags fields s σ sb hs ss ref u sol Lor b₀ B U depth angle shape bound act q
 have member:P.source⊆K:=by rw [src];exact keep
 have literal(v:Q)(h:v∈P.source):P v=actualFillingDoubleIncl d true ⟨v,member h⟩:=copy v (src ▸ h)
 have smooth(p:D):ContDiffOn ℝ ∞ (u∘(A'.chart p).symm) (A'.chart p).target:=by
   have m:(A'.chart p)∈IsManifold.maximalAtlas CutModel ∞ D:=by
     rw [charts p];exact IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) ⟨j p,rfl⟩
   exact contMDiffOn_iff_contDiffOn.mp (sol.1.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas m))
 have rd(p v:Q)(hp:p∈P.source)(hv:v∈P.source)(hv':v∈(extChartAt CutModel p).source):=
   reg A' F j charts tags fields p v hp hv hv'
 apply solve K d A' F P member literal s σ hs ss u smooth sol.2.2.1 sol.2.2.2 Lor b₀ B U depth angle
 · intro p v hp hv hv'
   have z:=rd p v hp hv hv'
   exact ⟨z.1,z.2.1,z.2.2 s sb⟩
 · intro x hx;exact ⟨(shape x hx).1,(shape x hx).2.2⟩
 · intro x hx y
   have h:=shape x hx
   obtain ⟨p,r⟩:=allAngles (depth x) ⟨ab.trans ((le_max_left b' b₀).trans_lt h.1),h.2.1⟩ y
   exact ⟨p,src.symm ▸ r⟩
 · exact bound
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_every_genuine_retained_angular_annulus_of_one_actual_cofinal_sharp_filling_has_its_own_whole_smooth_corotating_roof_and_physical_graph_event_from_a_single_stationary_end_price
