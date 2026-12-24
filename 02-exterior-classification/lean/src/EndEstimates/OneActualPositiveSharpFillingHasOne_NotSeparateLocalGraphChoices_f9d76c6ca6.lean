import C30RTod6TheGenuineLateSharpFillingsProvideTheirActualUniqueMaterialGraphsAndNativeFourTensorsOnAWholeFixedRindlerWindowAfterChoosingItsScaleBeforeTheCut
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

/-- Literal open part of the normalized angular chart between the positive copying wall and a fixed physical end depth. The domain is not selected by a graph or by a compact subset of it. -/
def c30rTod6EntireOriginalMovingAnnulus {C:Type*}[TopologicalSpace C](θ:OpenPartialHomeomorph C Ω)(y:Ω)(ε b lo:ℝ):Opens V:=
  ⟨(fun x:V=>ε*x 0) ⁻¹' Ioo (Real.exp (-b)) (Real.exp (-lo)) ∩ (fun x:V=>y+ε • (x 1,x 2)) ⁻¹' θ.target,by
    let rd(i:Ix3):V→L[ℝ]ℝ:=EuclideanSpace.proj i
    have rs:ContDiff ℝ ∞ (fun x:V=>ε*x 0):=contDiff_const.mul (rd 0).contDiff
    have as':ContDiff ℝ ∞ (fun x:V=>y+ε • (x 1,x 2)):=(contDiff_const (c:=y)).add (((rd 1).contDiff.prodMk (rd 2).contDiff).const_smul ε)
    exact (isOpen_Ioo.preimage rs.continuous).inter (θ.open_target.preimage as'.continuous)⟩

/-- On one actual compact double a single unchanged positive page works for every scale and angular chart, on its full true truncated annulus. The unique roof is specified intrinsically by the original graph on the literal positive inclusion, so restrictions from different buffered compacts cannot represent competing solutions. -/
theorem c30rTod6_one_actual_positive_sharp_filling_has_the_same_unique_material_height_on_its_entire_true_radial_window_and_on_every_overlapping_angular_read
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
 ∀(b₀:ℝ),∃bF:ℝ,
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
   (∀q∈P.source,∃hq:q∈K, P q=actualFillingDoubleIncl d true ⟨q,hq⟩) ∧
   ∀[T2Space D][PreconnectedSpace D]
     (A':ActualSpatialMetricAtlas D)(F:C30RTod5ActualSameFillingSharpFamily A')
     (j:D→C30RTod5SignedFillIndex H J),
     (∀x,A'.chart x=C.chart (j x))→(∀p:K,0<d p→j (actualFillingDoubleIncl d true p)=.inl (true,p.val))→
     (∀s∈band,∀x y,F.G s x y=Z.actualTensor s (j x) y)→
     ∀(s σ:ℝ),s∈band→s∈Icc (0:ℝ) 1→σ^2=1→∀(ref:D)(u:D→ᵇℝ),
     C30RTod5ActualNormalizedSharpZero F ref s u→
     (∀p y,y∈(A'.chart p).target→∃L':E≃L[ℝ]E,∀v w,actualFillingPair4 (F.G s p y) v w=graphMinkowskiPair (L' v) (L' w))→
     ∀(B:ℝ),(∀v:D,v.val.2.val∈(e i).source ∧ b₀≤(e i v.val.2.val).1→|u v|≤B)→
     ∀(θ:OpenPartialHomeomorph (Y i) Ω),(ContMDiffOn I₂ I₂ ∞ θ.symm θ.target)→
     ∀(y:Ω)(ε:ℝ),0<ε→
     let U:=c30rTod6EntireOriginalMovingAnnulus θ y ε (b i) bF
     let depth:=fun x:V=>-Real.log (ε*x 0)
     let angle:=fun x:V=>θ.symm (y+ε • (x 1,x 2))
     let act:=c30rTod6NativeFiniteClockPhase phase.action phase.ang σ
     let q:=fun z:V×ℝ=>(e i).symm (depth z.1,act.eval (-z.2) (angle z.1))
     (∀p v,p∈P.source→v∈P.source→v∈(extChartAt CutModel p).source→let k:=extChartAt CutModel p
        P v∈(A'.chart (P p)).source ∧ A'.chart (P p) (P v)=k v ∧ ∀t:ℝ,
        (F.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (t,k v))=
          c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,k v))) ∧
     (∀x∈U,∀t:ℝ,q (x,t)∈P.source ∧ ContMDiffAt 𝓘(ℝ,V×ℝ) CutModel ∞ q (x,t)) ∧
     ∃h:V→ℝ,ContDiffOn ℝ ∞ h U ∧ ∀x∈U,|h x|≤B ∧
       (∀t:ℝ,σ*t=u (P (q (x,t))) ↔ t=h x) ∧
       (∀t:ℝ, (∃hit:q (x,t)∈K,σ*t=u (actualFillingDoubleIncl d true ⟨q (x,t),hit⟩)) ↔ t=h x) ∧
       ∃hit:q (x,h x)∈K,let v:=actualFillingDoubleIncl d true ⟨q (x,h x),hit⟩
         σ*h x=u v ∧ (N.product (σ*h x,q (x,h x))).val=(N.product (u v,q (x,h x))).val:=by
 classical
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 intro es b₀
 obtain ⟨bF,af,lf,solve⟩:=c30rTod6_the_positive_sharp_filling_graphs_uniformly_bounded_on_the_true_stationary_end_have_the_same_smooth_corotating_height_and_unique_physical_graph_event_on_every_retained_angular_window N Qe (e i) (a i) l κ kp (targets i) X₀ phase travel gap es
 obtain ⟨bM,_,_,motion⟩:=c30rTod6_the_same_selected_original_positive_cap_supplies_the_genuine_physical_timelike_columns_and_full_smooth_material_chart_for_both_true_time_signs_at_all_real_times N (e i) (a i) l κ kp (targets i) X₀ phase travel gap es
 let lo:=max (max bF b₀) bM
 refine ⟨lo,?_⟩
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
 have member:P.source⊆K:=by rw [src];exact keep
 have literal(v:Q)(vP:v∈P.source):P v=actualFillingDoubleIncl d true ⟨v,member vP⟩:=copy v (src ▸ vP)
 refine ⟨P,?_,fun v hv=>⟨member hv,literal v hv⟩,?_⟩
 · intro v;rw [src];exact descr v
 intro _ _ A' F j charts tags fields s σ sb sf ss ref u sol Lor B bound θ inv y ε ep U depth angle act q
 have smooth(p:D):ContDiffOn ℝ ∞ (u∘(A'.chart p).symm) (A'.chart p).target:=by
   have m:(A'.chart p)∈IsManifold.maximalAtlas CutModel ∞ D:=by
     rw [charts p];exact IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) ⟨j p,rfl⟩
   exact contMDiffOn_iff_contDiffOn.mp (sol.1.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas m))
 have rd(p v:Q)(hp:p∈P.source)(hv:v∈P.source)(hv':v∈(extChartAt CutModel p).source):=
   reg A' F j charts tags fields p v hp hv hv'
 let read(i:Ix3):V→L[ℝ]ℝ:=EuclideanSpace.proj i
 have rad:ContDiff ℝ ∞ (fun x:V=>ε*x 0):=contDiff_const.mul (read 0).contDiff
 have ang:ContDiff ℝ ∞ (fun x:V=>y+ε • (x 1,x 2)) :=
   (contDiff_const (c:=y)).add (((read 1).contDiff.prodMk (read 2).contDiff).const_smul ε)
 have window(x:V)(hx:x∈U): lo<depth x ∧ depth x<b i ∧ ContDiffAt ℝ ∞ depth x ∧ ContMDiffAt 𝓘(ℝ,V) I₂ ∞ angle x:=by
   change (Real.exp (-(b i))<ε*x 0 ∧ ε*x 0<Real.exp (-lo)) ∧ y+ε • (x 1,x 2)∈θ.target at hx
   have pos:0<ε*x 0:=(Real.exp_pos _).trans hx.1.1
   have ld:Real.log (ε*x 0)< -lo:=(Real.log_lt_iff_lt_exp pos).mpr hx.1.2
   have ud: -(b i)<Real.log (ε*x 0):=(Real.lt_log_iff_exp_lt pos).mpr hx.1.1
   refine ⟨by change lo< -Real.log (ε*x 0);linarith only [ld],by change -Real.log (ε*x 0)<b i;linarith only [ud],?_,?_⟩
   · exact ((Real.contDiffAt_log.mpr pos.ne').comp x rad.contDiffAt).neg
   · exact (inv.contMDiffAt (θ.open_target.mem_nhds hx.2)).comp x (contMDiffAt_iff_contDiffAt.mpr ang.contDiffAt)
 have geometry(x:V)(hx:x∈U):max bF b₀<depth x ∧ ContDiffAt ℝ ∞ depth x ∧ ContMDiffAt 𝓘(ℝ,V) I₂ ∞ angle x:=
   ⟨(le_max_left _ _).trans_lt (window x hx).1,(window x hx).2.2⟩
 have inside(x:V)(hx:x∈U)(w:Y i):(depth x,w)∈(e i).target ∧ (e i).symm (depth x,w)∈P.source:=by
   have pastb:a i<depth x:=af.trans ((le_max_left _ _).trans_lt (geometry x hx).1)
   obtain ⟨t,m⟩:=allAngles (depth x) ⟨pastb,(window x hx).2.1⟩ w;exact ⟨t,src.symm ▸ m⟩
 have every(x:V)(hx:x∈U)(t:ℝ):q (x,t)∈P.source ∧ ContMDiffAt 𝓘(ℝ,V×ℝ) CutModel ∞ q (x,t):=by
   refine ⟨(inside x hx _).2,?_⟩
   exact (motion σ ss).2.2 depth angle x t ((le_max_right _ _).trans_lt (window x hx).1) (geometry x hx).2.1 (geometry x hx).2.2
 refine ⟨?_,every,?_⟩
 · intro p v hp hv hv';have rr:=rd p v hp hv hv';exact ⟨rr.1,rr.2.1,rr.2.2 s sb⟩
 obtain ⟨h,hs,roots⟩:=solve K d A' F P member literal s σ sf ss u smooth sol.2.2.1 sol.2.2.2 Lor b₀ B U depth angle
    (fun p v hp hv hv'=>by have rr:=rd p v hp hv hv';exact ⟨rr.1,rr.2.1,rr.2.2 s sb⟩)
    geometry inside bound
 refine ⟨h,hs,?_⟩
 intro x hx
 obtain ⟨hb,un,hit⟩:=roots x hx
 refine ⟨hb,un,?_,hit⟩
 intro t
 have hsP: q (x,t)∈P.source:=(every x hx t).1
 constructor
 · rintro ⟨_,height⟩
   apply (un t).mp
   rw [literal _ hsP]
   exact height
 · intro yes
   refine ⟨member hsP,?_⟩
   rw [←literal _ hsP]
   exact (un t).mpr yes
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_one_actual_positive_sharp_filling_has_the_same_unique_material_height_on_its_entire_true_radial_window_and_on_every_overlapping_angular_read
