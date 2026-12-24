import C30RTod6OneOriginalPositiveAngularBodyHasAFinitePhysicalComparisonBookAndASingleFixedRadiusBeforeChoosingAnyFamilyOfMaximalRootsOrTheirTrueNativeDoubles
import C30RTod6ThePhysicalPositiveInclusionOfEachSharpDoubleDefinesItsOwnUncutCorotatingRoofIndependentlyOfEveryToleranceOrChosenTotalExtension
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
universe uM
variable {M:Type uM}{S I J:Type*}[TopologicalSpace M][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
 [ChartedSpace E M][IsManifold STModel ∞ M][TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
 {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}[Fintype I]{Y:I→Type*}[∀i,TopologicalSpace (Y i)]
local notation "Q"=>C30RBase H



open Filter Matrix ClassificationInput WedgeEdge
universe uT

/-- Call the comparison book on the literal positive page of the user's physical doubles.
Only its native stationary solutions and an end-wide height price enter; the open inclusion,
unchanged native four-metric, unique smooth corotating height and equality to the original
spacetime event are produced here, not required from an exterior estimate. -/
theorem c30rTod6TheLiteralCofinalNativeRootOfTheActualPhysicalDoubleHasSmallLapseOnItsTrueFixedSphere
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
 ∀b₀:ℝ,∃lo:ℝ,l≤lo ∧
 ∀(θ:OpenPartialHomeomorph (Y i) Ω),(ContMDiffOn I₂ I₂ ∞ θ.symm θ.target)→
 ∀(Xw:E→M)(σ μ ν B ε η ba width v₀:ℝ)(y:Ω),σ^2=1→0<ε→
 let act:=c30rTod6NativeFiniteClockPhase phase.action phase.ang σ
 c30rTod6ThisActualFixedPositiveComparisonSphereAppliesToAllNativeCompactRootData.{uM,_,_,_} Qe N (e i) θ act Xw κ μ ν B σ lo y v₀ ε η ba width→
 ∀(b c:ℕ→I→ℝ)(outer:I→Bool)(φ:ℕ→I→ℝ→ℝ),
 Tendsto (fun n=>b n i) atTop atTop→
 (∀n k,b n k+1+Real.log 8<c n k)→(∀n k,StrictAnti (φ n k))→(∀n k,φ n k (b n k)=1)→
 ∀(X:∀n,C30RTod5SamePhysicalCutRadius e (c n) (φ n))(L:(ℝ×Ω)≃L[ℝ]V)
 (A:∀n,ActualFillingOriginalInteriorAndTerminalCharts ((X n).radius∘(Subtype.val:c30rTod5SameOriginalCut e (c n)→Q)) Q J Ω)
 (R:∀n,C30RTod5ActualSameTruncationShellRoster (A n) L I)(δ:ℝ),0≤δ→
 ∀(W:∀n,C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe (A n) L (R n) (Icc δ 1))
 (old:Bool×Q)(terminal:J)(base:∀n,c30rTod5SameOriginalCut e (c n)),
 (∀n k,(R n).side k=Subtype.val ⁻¹' (e k).source)→
 (∀n k,let gap:=(c30rTod5PhysicalDepthGap (outer k) (c n k) (b n k))⁻¹
       let eps:=c30rTod5OriginalRatioScale (outer k) (c n k)
       (R n).hi k=gap*(if outer k then 2*eps else 3*eps/4))→
 let K:=fun n=>c30rTod5SameOriginalCut e (c n)
 let d:=fun n=>(X n).radius∘(Subtype.val:K n→Q)
 let D:=fun n=>ActualFillingDouble (d n)
 let C:=fun n=>(A n).closedWrittenDoubleCover.repackNative L
 letI(n:ℕ):ChartedSpace V (D n):=(C n).sameChartedSpace (d n)
 letI(n:ℕ):IsManifold CutModel ∞ (D n):=(C n).sameDoubleIsManifold (d n)
 let Z:=fun n=>(W n).actualWholePhysicalFill old terminal
 ∀[∀n,T2Space (D n)][∀n,PreconnectedSpace (D n)]
 (A':∀n,ActualSpatialMetricAtlas (D n))(F:∀n,C30RTod5ActualSameFillingSharpFamily (A' n))
 (j:∀n,D n→C30RTod5SignedFillIndex H J),
 (∀n x,(A' n).chart x=(C n).chart (j n x))→(∀n (p:K n),0<d n p→j n (actualFillingDoubleIncl (d n) true p)=.inl (true,p.val))→
 (∀n s,s∈Icc δ 1→∀x y,(F n).G s x y=(Z n).actualTensor s (j n x) y)→
 ∀(s:ℕ→ℝ),(∀n,s n∈Icc δ 1)→∀(ref:∀n,D n)(u:∀n,D n→ᵇℝ),
 (∀n,C30RTod5ActualNormalizedSharpZero (F n) (ref n) (s n) (u n))→
 (∀n p z,z∈((A' n).chart p).target→∃L':E≃L[ℝ]E,∀v w,actualFillingPair4 ((F n).G (s n) p z) v w=graphMinkowskiPair (L' v) (L' w))→
 (∀n(v:D n),v.val.2.val∈(e i).source ∧ b₀≤(e i v.val.2.val).1→|u n v|≤B)→
 let q:=fun z:V×ℝ=>(e i).symm (-Real.log (ε*z.1 0),act.eval (-z.2) (θ.symm (y+ε • (z.1 1,z.1 2))))
 let h:=fun n=>c30rTod6LiteralCorotatingRoofOfAnActualUnchangedPositivePage (K n) (actualFillingDoubleIncl (d n) true) (fun v=>u n v) σ q
 let U:=fun n=>c30rTod6EntireOriginalMovingAnnulus θ y ε (b n i) lo
 (∀n,ContDiffOn ℝ ∞ (h n) (U n) ∧ ∀x∈U n,|h n x|≤B ∧
   ∀t:ℝ,(∃hit:q (x,t)∈K n,σ*t=u n (actualFillingDoubleIncl (d n) true ⟨q (x,t),hit⟩))↔t=h n x) ∧
 (∀n,∀x∈ball (0:V) 1∩{z|0<z 0},x∈U n→∃hit:q (x,h n x)∈K n,
  (N.product (u n (actualFillingDoubleIncl (d n) true ⟨q (x,h n x),hit⟩),q (x,h n x))).val=Xw (c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ (actualAxisRepack.symm (h n x,x)))) ∧
 ∀ρ∈Ioc (0:ℝ) width,∀ᶠ n in atTop,∀x:V,(s n,(y.1+ε*x 1,y.2+ε*x 2))∈closedBall (v₀,y) ba→ε*x 0=ρ→
 c30rTod6EveryOriginalBaseNormalOfThisActualFiniteMeridianHasSmallLapse Qe Xw μ ν κ ε y (s n) (h n) x η:=by
 classical
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 intro es b₀
 obtain ⟨deep,install⟩:=c30rTod6_the_literal_original_positive_page_of_one_actual_sharp_double_produces_the_same_smooth_meridian_height_for_all_filling_and_normal_tests_without_selecting_a_roof N Qe e a targets disj i l κ kp X₀ phase travel gap es b₀
 let lo:=max l deep
 refine ⟨lo,le_max_left _ _,?_⟩
 intro θ θs Xw σ μ ν B ε η ba width v₀ y ss ep act sector b c outer φ grows late anti one X L A R δ dp W old terminal base side scale K d D C Z
 letI(n:ℕ):ChartedSpace V (D n):=(C n).sameChartedSpace (d n)
 letI(n:ℕ):IsManifold CutModel ∞ (D n):=(C n).sameDoubleIsManifold (d n)
 intro _ _ A' F j charts tags eqn s sb ref u sol lor bounded q h U
 have s01(n:ℕ):s n∈Icc (0:ℝ) 1:=⟨dp.trans (sb n).1,(sb n).2⟩
 choose P src inc prep using fun n=>install (b n) (c n) outer (φ n) (late n) (anti n) (one n) (X n) L (A n) (R n) (Icc δ 1) (W n) old terminal (base n) (side n) (scale n)
 let V₀:=fun n=>c30rTod6EntireOriginalMovingAnnulus θ y ε (b n i) deep
 have smaller(n:ℕ):(U n:Set V)⊆V₀ n:=by
   intro x hx
   exact ⟨⟨hx.1.1,hx.1.2.trans_le (Real.exp_le_exp.mpr (neg_le_neg (le_max_right l deep)))⟩,hx.2⟩
 have entry(n:ℕ):=prep n (A' n) (F n) (j n) (charts n) (tags n) (eqn n) (s n) σ (sb n) (s01 n) ss (ref n) (u n) (sol n) (lor n) B (bounded n) θ θs y ε ep
 have sm(n:ℕ)(p:D n):ContDiffOn ℝ ∞ (u n∘((A' n).chart p).symm) ((A' n).chart p).target:=by
   have m:((A' n).chart p)∈IsManifold.maximalAtlas CutModel ∞ (D n):=by
     rw [charts n p];exact IsManifold.subset_maximalAtlas (I:=CutModel) (n:=∞) ⟨j n p,rfl⟩
   exact contMDiffOn_iff_contDiffOn.mp ((sol n).1.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas m))
 have native(n:ℕ)(p:D n)(z:V)(hz:z∈((A' n).chart p).target):∃L:E≃L[ℝ]E,∀v w,chartB (((F n).nativeSharp (s n)).metricAt 0 p) (actualAxisRepack.symm (0,z)) v w=graphMinkowskiPair (L v) (L w):=by
   obtain ⟨L,g⟩:=lor n p z hz
   refine ⟨L,?_⟩;intro v w
   let G:=((F n).nativeSharp (s n)).metricAt 0 p
   let pos:=actualFillingNativeADMRead p z
   have swap:actualFillingPair4 (G pos) w v=chartB G pos v w:=by
     rw [actualFillingPair4,chartB_eval];apply Finset.sum_congr rfl;intro k _
     rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro t _;ring
   change chartB G pos v w=_
   rw [←swap]
   change actualFillingPair4 (((F n).nativeSharp (s n)).metricAt 0 p (actualFillingNativeADMRead p z)) w v=_
   rw [(F n).nativeSharpReadsAllOriginalMetricSlots,g]
   simp only [graphMinkowskiPair,mul_comm]
 have hsm(n:ℕ):ContDiffOn ℝ ∞ (h n) (U n):=(entry n).2.2.1.mono (smaller n)
 have row(n:ℕ)(x:V)(hx:x∈U n):=(entry n).2.2.2 x (smaller n hx)
 obtain ⟨_,events,price⟩:=sector A' (fun n=>(F n).nativeSharp (s n)) P δ s (fun _=>0) (fun n=>b n i) sb dp grows u sm (fun n=>(sol n).2.2.1) (fun n=>(sol n).2.2.2) native
   (fun n=>(entry n).1) (fun n x hx=>(entry n).2.1 x (smaller n hx))
   (fun n=>⟨h n,hsm n,fun x hx=>⟨(row n x hx).1,(row n x hx).2.1⟩⟩) h (fun n x hx=>(row n x hx).2.1)
 refine ⟨fun n=>⟨hsm n,fun x hx=>⟨(row n x hx).1,(row n x hx).2.2.1⟩⟩,?_,price⟩
 intro n x xp xu
 have member:q (x,h n x)∈(P n).source:=((entry n).2.1 x (smaller n xu) (h n x)).1
 obtain ⟨hit,ident⟩:=inc n _ member
 refine ⟨hit,?_⟩
 change (N.product (u n (actualFillingDoubleIncl (d n) true ⟨q (x,h n x),hit⟩),q (x,h n x))).val=_
 rw [←ident]
 exact events n x xp xu
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6TheLiteralCofinalNativeRootOfTheActualPhysicalDoubleHasSmallLapseOnItsTrueFixedSphere
