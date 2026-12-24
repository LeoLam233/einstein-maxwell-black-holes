import C30RTod6OneActualPositiveSharpFillingHasOneCanonicalHeightOnItsEntireRetainedCorotatingAnnulusForAllRadiiAndNotSeparateLocalGraphChoices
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


noncomputable def c30rTod6LiteralCorotatingRoofOfAnActualUnchangedPositivePage {Domain T:Type*}
 (K:Set Domain)(j:K→T)(u:T→ℝ)(σ:ℝ)(q:V×ℝ→Domain)(x:V):ℝ:=by
 classical
 exact if root:∃t:ℝ,∃hq:q (x,t)∈K,σ*t=u (j ⟨q (x,t),hq⟩) then root.choose else 0

theorem c30rTod6_the_literal_positive_page_roof_equals_any_actual_graph_height_whose_point_on_the_original_cut_is_uniquely_prescribed
 {T Domain:Type*}(K:Set Domain)(j:K→T)(u:T→ℝ)(σ:ℝ)(q:V×ℝ→Domain)(x:V)(h:ℝ)
 (law:∀t:ℝ,(∃hq:q (x,t)∈K,σ*t=u (j ⟨q (x,t),hq⟩)) ↔ t=h):
 c30rTod6LiteralCorotatingRoofOfAnActualUnchangedPositivePage K j u σ q x=h:=by
 classical
 have t:∃t:ℝ,∃hq:q (x,t)∈K,σ*t=u (j ⟨q (x,t),hq⟩):=⟨h,(law h).mpr rfl⟩
 unfold c30rTod6LiteralCorotatingRoofOfAnActualUnchangedPositivePage
 rw [dif_pos t]
 exact (law t.choose).mp t.choose_spec

/-- The original strict positive inclusion, the true stationary solution and its actual angular/radial flight determine a named roof independent of all receiver tolerances. The native page is chosen before the solution, and the canonical roof simultaneously has the complete smoothness, full orbit uniqueness, same four-dimensional events and retained metric of its previous local receiver. -/
theorem c30rTod6_the_literal_original_positive_page_of_one_actual_sharp_double_produces_the_same_smooth_meridian_height_for_all_filling_and_normal_tests_without_selecting_a_roof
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
     let h:V→ℝ:=c30rTod6LiteralCorotatingRoofOfAnActualUnchangedPositivePage K (actualFillingDoubleIncl d true) (fun v=>u v) σ q
     (∀p v,p∈P.source→v∈P.source→v∈(extChartAt CutModel p).source→let k:=extChartAt CutModel p
        P v∈(A'.chart (P p)).source ∧ A'.chart (P p) (P v)=k v ∧ ∀t:ℝ,
        (F.nativeSharp s).metricAt 0 (P p) (actualAxisRepack.symm (t,k v))=
          c30rGSharpFromOriginal N Qe p s (actualAxisRepack.symm (t,k v))) ∧
     (∀x∈U,∀t:ℝ,q (x,t)∈P.source ∧ ContMDiffAt 𝓘(ℝ,V×ℝ) CutModel ∞ q (x,t)) ∧
     ContDiffOn ℝ ∞ h U ∧ ∀x∈U,|h x|≤B ∧
       (∀t:ℝ,σ*t=u (P (q (x,t))) ↔ t=h x) ∧
       (∀t:ℝ, (∃hit:q (x,t)∈K,σ*t=u (actualFillingDoubleIncl d true ⟨q (x,t),hit⟩)) ↔ t=h x) ∧
       ∃hit:q (x,h x)∈K,let v:=actualFillingDoubleIncl d true ⟨q (x,h x),hit⟩
         σ*h x=u v ∧ (N.product (σ*h x,q (x,h x))).val=(N.product (u v,q (x,h x))).val:=by
 classical
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 intro es b₀
 obtain ⟨lo,prep⟩:=c30rTod6_one_actual_positive_sharp_filling_has_the_same_unique_material_height_on_its_entire_true_radial_window_and_on_every_overlapping_angular_read N Qe e a targets disj i l κ kp X₀ phase travel gap es b₀
 refine ⟨lo,?_⟩
 intro b c outer φ late anti one X L A R band W old terminal base side scale K d D C Z
 letI:ChartedSpace V D:=C.sameChartedSpace d
 letI:IsManifold CutModel ∞ D:=C.sameDoubleIsManifold d
 obtain ⟨P,source,inc,entry⟩:=prep b c outer φ late anti one X L A R band W old terminal base side scale
 refine ⟨P,source,inc,?_⟩
 intro _ _ A' F j charts tags fields s σ sb sf ss ref u sol lor B bound θ inv y ε ep U depth angle act q height
 obtain ⟨reg,every,h,hs,fiber⟩:=entry A' F j charts tags fields s σ sb sf ss ref u sol lor B bound θ inv y ε ep
 have same:EqOn height h U:=by
   intro x hx
   exact c30rTod6_the_literal_positive_page_roof_equals_any_actual_graph_height_whose_point_on_the_original_cut_is_uniquely_prescribed K (actualFillingDoubleIncl d true) (fun v=>u v) σ q x (h x) ((fiber x hx).2.2.1)
 refine ⟨reg,every,hs.congr same,?_⟩
 intro x hx
 rw [same hx]
 exact fiber x hx
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_literal_positive_page_roof_equals_any_actual_graph_height_whose_point_on_the_original_cut_is_uniquely_prescribed
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_literal_original_positive_page_of_one_actual_sharp_double_produces_the_same_smooth_meridian_height_for_all_filling_and_normal_tests_without_selecting_a_roof
