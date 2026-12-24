import C30RTod6EveryCompactSetOfGenuineMovingAngularCentresSharesOneSpacetimeRindlerRectangleAndOnePositivePhysicalScaleInTheActualOrdinaryAndBothMixedOriginalWriters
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

/-- The open native spatial measuring window and cofinal cutoff index are chosen once for an entire compact set of moving true angular centres. The two lower cutoffs are set only after the physical scale ε is fixed. -/
private theorem spatialRoomsBeforeAngularCenter6
 {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold I₂ ∞ C]
 (θ:OpenPartialHomeomorph C Ω)(inv:ContMDiffOn I₂ I₂ ∞ θ.symm θ.target)
 (D:Set Ω)(dc:IsCompact D)(dy:D⊆θ.target)(K:Set V)(kc:IsCompact K)(ne:K.Nonempty)
 (pos:∀x∈K,0<x 0)(low:ℝ)(cuts:ℕ→ℝ)(late:Tendsto cuts atTop atTop):
 ∃ε₀>0,∀ε∈Ioc (0:ℝ) ε₀,∃N:ℕ,∀n≥N,∃U:Opens V,K⊆U ∧
 ∀y∈D,∀x∈U,(0<x 0 ∧ low< -Real.log (ε*x 0) ∧ -Real.log (ε*x 0)<cuts n ∧ y+ε • (x 1,x 2)∈θ.target) ∧
 ContDiffAt ℝ ∞ (fun v:V=>-Real.log (ε*v 0)) x ∧
 ContMDiffAt 𝓘(ℝ,V) I₂ ∞ (fun v:V=>θ.symm (y+ε • (v 1,v 2))) x:=by
 classical
 let read(i:Ix3):V→L[ℝ]ℝ:=EuclideanSpace.proj i
 let r:=fun q:(Ω×V)×ℝ=>q.2*(q.1.2 0)
 let a:=fun q:(Ω×V)×ℝ=>q.1.1+q.2 • (q.1.2 1,q.1.2 2)
 have xc:Continuous (fun q:(Ω×V)×ℝ=>q.1.2):=continuous_snd.comp continuous_fst
 have yc:Continuous (fun q:(Ω×V)×ℝ=>q.1.1):=continuous_fst.comp continuous_fst
 have rc(i:Ix3):Continuous (fun q:(Ω×V)×ℝ=>q.1.2 i):=(read i).continuous.comp xc
 have cr:Continuous r:=continuous_snd.mul (rc 0)
 have ca:Continuous a:=yc.add (continuous_snd.smul ((rc 1).prodMk (rc 2)))
 let T:Set ((Ω×V)×ℝ):=r ⁻¹' Iio (Real.exp (-low))∩a ⁻¹' θ.target
 have top:IsOpen T:=(isOpen_Iio.preimage cr).inter (θ.open_target.preimage ca)
 have at0:∀y∈D,∀x∈K,((y,x),(0:ℝ))∈T:=by
   intro y hy x _
   change (0:ℝ)*x 0<Real.exp (-low) ∧ y+(0:ℝ) • (x 1,x 2)∈θ.target
   rw [zero_mul,zero_smul,add_zero];exact ⟨Real.exp_pos _,dy hy⟩
 obtain ⟨δ,dp,O,W,inO,inW,whole⟩:=c30rTod6_two_compact_families_inside_the_true_open_zero_slice_admit_one_product_neighborhood_and_one_common_positive_scale D dc K kc T top at0
 refine ⟨δ,dp,?_⟩
 intro ε he
 obtain ⟨p,pk,le0⟩:=kc.exists_isMinOn (f:=fun x:V=>x 0) ne (read 0).continuous.continuousOn
 have pr:0<ε*p 0:=mul_pos he.1 (pos p pk)
 obtain ⟨N,hn⟩:=eventually_atTop.1 (late.eventually_ge_atTop (-Real.log (ε*p 0)+1))
 refine ⟨N,?_⟩
 intro n nn
 have pn: -cuts n<Real.log (ε*p 0):=by have := hn n nn;linarith
 have emin:Real.exp (-cuts n)<ε*p 0:=(Real.lt_log_iff_exp_lt pr).mp pn
 let pR:V→ℝ:=fun x=>ε*x 0
 have rs:ContDiff ℝ ∞ pR:=contDiff_const.mul (read 0).contDiff
 let U:Opens V:=⟨(W:Set V)∩pR ⁻¹' Ioi (Real.exp (-cuts n)),W.isOpen.inter (isOpen_Ioi.preimage rs.continuous)⟩
 refine ⟨U,fun x hx=>⟨inW hx,emin.trans_le (mul_le_mul_of_nonneg_left (le0 hx) he.1.le)⟩,?_⟩
 intro y hy x hx
 have test:ε*x 0<Real.exp (-low) ∧ y+ε • (x 1,x 2)∈θ.target:=whole y (inO hy) x hx.1 ε he
 have hi:Real.exp (-cuts n)<ε*x 0:=hx.2
 have v:0<ε*x 0:=(Real.exp_pos _).trans hi
 have hL:Real.log (ε*x 0)< -low:=(Real.log_lt_iff_lt_exp v).mpr test.1
 have hU: -cuts n<Real.log (ε*x 0):=(Real.lt_log_iff_exp_lt v).mpr hi
 refine ⟨⟨pos_of_mul_pos_right v he.1.le,by linarith,by linarith,test.2⟩,?_,?_⟩
 · exact ((Real.contDiffAt_log.mpr v.ne').comp x rs.contDiffAt).neg
 · have pair:ContDiff ℝ ∞ (fun v:V=>(v 1,v 2)):=(read 1).contDiff.prodMk (read 2).contDiff
   have ang:ContDiff ℝ ∞ (fun v:V=>y+ε • (v 1,v 2)):=(contDiff_const (c:=y)).add (pair.const_smul ε)
   exact (inv.contMDiffAt (θ.open_target.mem_nhds test.2)).comp x (contMDiffAt_iff_contDiffAt.mpr ang.contDiffAt)

/-- The spatial window is not chosen after seeing the proof on a particular filling. A true positive scale first covers the fixed receiving compact in the chart; all sufficiently late cuts and all actual solutions on those cuts then have their own native chart, smooth material event at all times and unique bounded graph, with its actual native metric identification available on the very same page. -/
theorem c30rTod6_one_original_retained_page_and_one_cofinal_cut_index_for_each_fixed_physical_scale_simultaneously_give_all_moving_angular_centres_their_own_true_smooth_registered_roofs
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
 ∀(θ:OpenPartialHomeomorph (Y i) Ω),(ContMDiffOn I₂ I₂ ∞ θ.symm θ.target)→
 ∀(centres:Set Ω),IsCompact centres→centres⊆θ.target→∀(box:Set V),IsCompact box→box.Nonempty→(∀x∈box,0<x 0)→
 ∀(b₀:ℝ)(cuts:ℕ→ℝ),Tendsto cuts atTop atTop→∃ε₀>0,
 ∀ε∈Ioc (0:ℝ) ε₀,∃N₀:ℕ,∀n≥N₀,∃U:Opens V,box⊆U ∧
 ∀(b c:I→ℝ)(outer:I→Bool)(φ:I→ℝ→ℝ),
 b i=cuts n → (∀k,b k+1+Real.log 8<c k)→(∀k,StrictAnti (φ k))→(∀k,φ k (b k)=1)→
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
     ∀(B:ℝ),(∀v:D,v.val.2.val∈(e i).source ∧ b₀≤(e i v.val.2.val).1→|u v|≤B)→
     ∀y∈centres,let depth:=fun x:V=>-Real.log (ε*x 0)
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
       ∃hit:q (x,h x)∈K,let v:=actualFillingDoubleIncl d true ⟨q (x,h x),hit⟩
         σ*h x=u v ∧ (N.product (σ*h x,q (x,h x))).val=(N.product (u v,q (x,h x))).val:=by
 classical
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 intro es θ inv centres dc dy box compact nonempty positive b₀ cuts grows
 obtain ⟨bF,af,lf,solve⟩:=c30rTod6_the_positive_sharp_filling_graphs_uniformly_bounded_on_the_true_stationary_end_have_the_same_smooth_corotating_height_and_unique_physical_graph_event_on_every_retained_angular_window N Qe (e i) (a i) l κ kp (targets i) X₀ phase travel gap es
 obtain ⟨bM,_,_,motion⟩:=c30rTod6_the_same_selected_original_positive_cap_supplies_the_genuine_physical_timelike_columns_and_full_smooth_material_chart_for_both_true_time_signs_at_all_real_times N (e i) (a i) l κ kp (targets i) X₀ phase travel gap es
 let lo:=max (max bF b₀) bM
 obtain ⟨ε₀,ep,eligible⟩:=spatialRoomsBeforeAngularCenter6 θ inv centres dc dy box compact nonempty positive lo cuts grows
 refine ⟨ε₀,ep,?_⟩
 intro ε he;obtain ⟨N₀,last⟩:=eligible ε he;refine ⟨N₀,?_⟩
 intro n hn;obtain ⟨U,cover,window⟩:=last n hn;refine ⟨U,cover,?_⟩
 intro b c outer φ cutEq late anti one X L A R band W old terminal base side scale K d D C Z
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
 · intro v;rw [src];exact descr v
 intro _ _ A' F j charts tags fields s σ sb hs ss ref u sol Lor B bound y hy depth angle act q
 have member:P.source⊆K:=by rw [src];exact keep
 have literal(v:Q)(h:v∈P.source):P v=actualFillingDoubleIncl d true ⟨v,member h⟩:=copy v (src ▸ h)
 have smooth(p:D):ContDiffOn ℝ ∞ (u∘(A'.chart p).symm) (A'.chart p).target:=by
   have m:(A'.chart p)∈IsManifold.maximalAtlas CutModel ∞ D:=by
     rw [charts p];exact IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) ⟨j p,rfl⟩
   exact contMDiffOn_iff_contDiffOn.mp (sol.1.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas m))
 have rd(p v:Q)(hp:p∈P.source)(hv:v∈P.source)(hv':v∈(extChartAt CutModel p).source):=
   reg A' F j charts tags fields p v hp hv hv'
 have geometry(x:V)(hx:x∈U):max bF b₀<depth x ∧ ContDiffAt ℝ ∞ depth x ∧ ContMDiffAt 𝓘(ℝ,V) I₂ ∞ angle x:=
   ⟨(le_max_left _ _).trans_lt (window y hy x hx).1.2.1,(window y hy x hx).2⟩
 have inside(x:V)(hx:x∈U)(w:Y i):(depth x,w)∈(e i).target ∧ (e i).symm (depth x,w)∈P.source:=by
   have pastb:a i<depth x:=af.trans ((le_max_left bF b₀).trans_lt (geometry x hx).1)
   have before:depth x<b i:=cutEq.symm ▸ (window y hy x hx).1.2.2.1
   obtain ⟨t,m⟩:=allAngles (depth x) ⟨pastb,before⟩ w;exact ⟨t,src.symm ▸ m⟩
 refine ⟨?_,?_,?_⟩
 · intro p v hp hv hv';have a':=rd p v hp hv hv';exact ⟨a'.1,a'.2.1,a'.2.2 s sb⟩
 · intro x hx t;refine ⟨(inside x hx _).2,?_⟩
   exact (motion σ ss).2.2 depth angle x t ((le_max_right _ _).trans_lt (window y hy x hx).1.2.1) (geometry x hx).2.1 (geometry x hx).2.2
 · apply solve K d A' F P member literal s σ hs ss u smooth sol.2.2.1 sol.2.2.2 Lor b₀ B U depth angle
   · intro p v hp hv hv'
     have w:=rd p v hp hv hv'
     exact ⟨w.1,w.2.1,w.2.2 s sb⟩
   · exact geometry
   · exact inside
   · exact bound
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_one_original_retained_page_and_one_cofinal_cut_index_for_each_fixed_physical_scale_simultaneously_give_all_moving_angular_centres_their_own_true_smooth_registered_roofs
