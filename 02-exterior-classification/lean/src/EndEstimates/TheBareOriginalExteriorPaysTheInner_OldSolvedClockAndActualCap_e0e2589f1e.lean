import C30RTod6TheBareOriginalUnitExteriorCarriesOneSolvedOldBookAndEveryRealPositiveCofinalFillingWithItsOwnMaterialFiniteEndPrices
import C30RTod6TheActualOuterFrontierOfTheSameOriginalCompactIsItsWholeTimelikeHarmonicSphereAndOnlyTheTrueInnerMarkedCutsRemain
import C30RTod6EveryActualMovingFillingNeedsOnlyTheMeasuredAffineAnglesOfItsGenuineMarksToPayAllTheLateReferenceAnglesOnTheWholeTrueInnerComparisonBoundary
import C30RTod5SameFixedFourCanonicalTerminalsPayTheirUnchangedTrueInverseClockOnEveryLateNormalizedOrbit
import C30RTod6TheTwoGenuinePositivePhysicalAnnuliGiveTheExactNativeLapseOfEveryLateRootInTheSameAmbientModuleAsItsActualComparisonClock
import C30RSeatSpin.OriginalPhysicalTheSameMeasuredFiniteBookRetainsTheActualSmoothInverseOfEveryOneOfItsSelectedOriginalAngularCharts
import C30RTod6ThePhysicalPositiveInclusionOfEachSharpDoubleDefinesItsOwnUncutCorotatingRoofIndependentlyOfEveryToleranceOrChosenTotalExtension
import C30RTod6EachCountedPositiveEndInTheActualCofinalCapBookPaysItsOwnGraphIndependentErnstFloorOnEveryOriginalMarkAllTheWayToZero
import C30RTod6EachActualRegisteredPositiveCapAlreadyOwnsItsCompleteFixedComparisonSphereProofOnExactlyTheNativeRotationClockAndItsGenuineUncutRimAtlas


/-! Each actual compact filling retains its own positive band, frame and normalization.  Only the original finite atlas is common. The closed physical interval in the meridian compactness argument is not a claim that any of the compact equations already has a root at zero. -/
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
theorem c30rTod6CompatibleAllBandProofLA1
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
 ∀(X:∀n,C30RTod5SamePhysicalCutRadius e (c n) (φ n))(L:ℕ→((ℝ×Ω)≃L[ℝ]V))
 (A:∀n,ActualFillingOriginalInteriorAndTerminalCharts ((X n).radius∘(Subtype.val:c30rTod5SameOriginalCut e (c n)→Q)) Q J Ω)
 (R:∀n,C30RTod5ActualSameTruncationShellRoster (A n) (L n) I)(δ:ℕ→ℝ),(∀n,0≤δ n)→
 ∀(W:∀n,C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe (A n) (L n) (R n) (Icc (δ n) 1))
 (old:ℕ→Bool×Q)(terminal:ℕ→J)(base:∀n,c30rTod5SameOriginalCut e (c n)),
 (∀n k,(R n).side k=Subtype.val ⁻¹' (e k).source)→
 (∀n k,let gap:=(c30rTod5PhysicalDepthGap (outer k) (c n k) (b n k))⁻¹
       let eps:=c30rTod5OriginalRatioScale (outer k) (c n k)
       (R n).hi k=gap*(if outer k then 2*eps else 3*eps/4))→
 let K:=fun n=>c30rTod5SameOriginalCut e (c n)
 let d:=fun n=>(X n).radius∘(Subtype.val:K n→Q)
 let D:=fun n=>ActualFillingDouble (d n)
 let C:=fun n=>(A n).closedWrittenDoubleCover.repackNative (L n)
 letI(n:ℕ):ChartedSpace V (D n):=(C n).sameChartedSpace (d n)
 letI(n:ℕ):IsManifold CutModel ∞ (D n):=(C n).sameDoubleIsManifold (d n)
 let Z:=fun n=>(W n).actualWholePhysicalFill (old n) (terminal n)
 ∀[∀n,T2Space (D n)][∀n,PreconnectedSpace (D n)]
 (A':∀n,ActualSpatialMetricAtlas (D n))(F:∀n,C30RTod5ActualSameFillingSharpFamily (A' n))
 (j:∀n,D n→C30RTod5SignedFillIndex H J),
 (∀n x,(A' n).chart x=(C n).chart (j n x))→(∀n (p:K n),0<d n p→j n (actualFillingDoubleIncl (d n) true p)=.inl (true,p.val))→
 (∀n s,s∈Icc (δ n) 1→∀x y,(F n).G s x y=(Z n).actualTensor s (j n x) y)→
 ∀(s:ℕ→ℝ),(∀n,s n∈Icc (δ n) 1)→∀(ref:∀n,D n)(u:∀n,D n→ᵇℝ),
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
 have s01(n:ℕ):s n∈Icc (0:ℝ) 1:=⟨(dp n).trans (sb n).1,(sb n).2⟩
 choose P src inc prep using fun n=>install (b n) (c n) outer (φ n) (late n) (anti n) (one n) (X n) (L n) (A n) (R n) (Icc (δ n) 1) (W n) (old n) (terminal n) (base n) (side n) (scale n)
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
 obtain ⟨_,events,price⟩:=sector A' (fun n=>(F n).nativeSharp (s n)) P 0 s (fun _=>0) (fun n=>b n i) s01 le_rfl grows u sm (fun n=>(sol n).2.2.1) (fun n=>(sol n).2.2.2) native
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
local notation "I₀"=>Icc (0:ℝ) 1


/-- Keep the very same smooth angular inverses in the actual original measured book so its genuine native quotient derivatives can be consumed without choosing another chart. The original filling chooses its smooth roof; the same small positive sphere belongs to both the physical comparison ball and its unchanged page at every marked angle. -/
theorem c30rTod6CompatibleAllBandProofLA2
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(a:I→ℝ)
 (targets:∀i,(e i).target=Ioi (a i)×ˢ(univ:Set (Y i)))
 (disj:Pairwise (fun i j=>Disjoint (e i).source (e j).source))
 (i:I)[CompactSpace (Y i)][ChartedSpace Ω (Y i)][IsManifold I₂ ∞ (Y i)](l κ:ℝ)(kp:0<κ)
 (X₀:C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))(phase:C30RTod5ActualCommonCapAngularPhase X₀)
 (travel:C30RTod5ActualOldInnerPhysicalTravel N (e i) l κ X₀ phase)
 (P₀:StationaryFlow (Y i))
 (physical:C30RTod6TheRegisteredRindlerEndSuppliesItsWholePhysicalFixedSphereMeridiansOnTheActualNativeOrbitClock N Qe (e i) P₀ phase.action phase.ang κ l)
 (gap:∀q:Q,c30rOriginalF H (N.product (0,q)).val<1):
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 ContMDiffOn PC CutModel ∞ (e i).symm (e i).target →
 ∀b₀ B η buffer:ℝ,0≤B→0<η→0<buffer→
 let Z₀:=↥I₀×Y i
 ∃(k:Y i→OpenPartialHomeomorph (Y i) Ω)(Xw:Y i→E→M)(σ μ ν lo width:ℝ)
 (J₀:Finset Z₀)(ε c₀:Z₀→ℝ),
 σ=phase.ang ∧ σ^2=1 ∧ 0<μ ∧ 0<ν ∧ μ*ν=1 ∧ l≤lo ∧ 0<width ∧ width<buffer ∧
 (∀m∈J₀,0<ε m) ∧ (∀s∈I₀,∀y:Y i,∃m∈J₀,y∈(k m.2).source ∧ (s,(k m.2) y)∈closedBall (m.1.val,(k m.2) m.2) (c₀ m)) ∧
 (∀ y:Y i,y∈(k y).source ∧ ContMDiffOn 𝓘(ℝ,Ω) 𝓘(ℝ,Ω) ∞ (k y).symm (k y).target) ∧
 let act:=c30rTod6NativeFiniteClockPhase phase.action phase.ang σ
 act=P₀ ∧
 ∀(b c:ℕ→I→ℝ)(outer:I→Bool)(φ:ℕ→I→ℝ→ℝ),
 Tendsto (fun n=>b n i) atTop atTop→
 (∀n k,b n k+1+Real.log 8<c n k)→(∀n k,StrictAnti (φ n k))→(∀n k,φ n k (b n k)=1)→
 ∀(X:∀n,C30RTod5SamePhysicalCutRadius e (c n) (φ n))(L:ℕ→((ℝ×Ω)≃L[ℝ]V))
 (A:∀n,ActualFillingOriginalInteriorAndTerminalCharts ((X n).radius∘(Subtype.val:c30rTod5SameOriginalCut e (c n)→Q)) Q J Ω)
 (R:∀n,C30RTod5ActualSameTruncationShellRoster (A n) (L n) I)(δ:ℕ→ℝ),(∀n,0≤δ n)→
 ∀(W:∀n,C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe (A n) (L n) (R n) (Icc (δ n) 1))
 (old:ℕ→Bool×Q)(terminal:ℕ→J)(base:∀n,c30rTod5SameOriginalCut e (c n)),
 (∀n k,(R n).side k=Subtype.val ⁻¹' (e k).source)→
 (∀n k,let gap:=(c30rTod5PhysicalDepthGap (outer k) (c n k) (b n k))⁻¹
       let eps:=c30rTod5OriginalRatioScale (outer k) (c n k)
       (R n).hi k=gap*(if outer k then 2*eps else 3*eps/4))→
 let K:=fun n=>c30rTod5SameOriginalCut e (c n)
 let d:=fun n=>(X n).radius∘(Subtype.val:K n→Q)
 let D:=fun n=>ActualFillingDouble (d n)
 let C:=fun n=>(A n).closedWrittenDoubleCover.repackNative (L n)
 letI(n:ℕ):ChartedSpace V (D n):=(C n).sameChartedSpace (d n)
 letI(n:ℕ):IsManifold CutModel ∞ (D n):=(C n).sameDoubleIsManifold (d n)
 let Z:=fun n=>(W n).actualWholePhysicalFill (old n) (terminal n)
 ∀[∀n,T2Space (D n)][∀n,PreconnectedSpace (D n)]
 (A':∀n,ActualSpatialMetricAtlas (D n))(F:∀n,C30RTod5ActualSameFillingSharpFamily (A' n))
 (j:∀n,D n→C30RTod5SignedFillIndex H J),
 (∀n x,(A' n).chart x=(C n).chart (j n x))→(∀n (p:K n),0<d n p→j n (actualFillingDoubleIncl (d n) true p)=.inl (true,p.val))→
 (∀n s,s∈Icc (δ n) 1→∀x y,(F n).G s x y=(Z n).actualTensor s (j n x) y)→
 ∀(s:ℕ→ℝ),(∀n,s n∈Icc (δ n) 1)→∀(ref:∀n,D n)(u:∀n,D n→ᵇℝ),
 (∀n,C30RTod5ActualNormalizedSharpZero (F n) (ref n) (s n) (u n))→
 (∀n p z,z∈((A' n).chart p).target→∃L':E≃L[ℝ]E,∀v w,actualFillingPair4 ((F n).G (s n) p z) v w=graphMinkowskiPair (L' v) (L' w))→
 (∀n(v:D n),v.val.2.val∈(e i).source ∧ b₀≤(e i v.val.2.val).1→|u n v|≤B)→
 let θ:=fun m:Z₀=>k m.2
 let ctr:=fun m:Z₀=>(θ m) m.2
 let q:=fun(m:Z₀)(z:V×ℝ)=>(e i).symm (-Real.log (ε m*z.1 0),act.eval (-z.2) ((θ m).symm (ctr m+ε m • (z.1 1,z.1 2))))
 let h:=fun(m:Z₀)(n:ℕ)=>c30rTod6LiteralCorotatingRoofOfAnActualUnchangedPositivePage (K n) (actualFillingDoubleIncl (d n) true) (fun v=>u n v) σ (q m)
 let U:=fun(m:Z₀)(n:ℕ)=>c30rTod6EntireOriginalMovingAnnulus (θ m) (ctr m) (ε m) (b n i) lo
 (∀m∈J₀,((∀n,ContDiffOn ℝ ∞ (h m n) (U m n) ∧ ∀x∈U m n,|h m n x|≤B ∧
   ∀t:ℝ,(∃hit:q m (x,t)∈K n,σ*t=u n (actualFillingDoubleIncl (d n) true ⟨q m (x,t),hit⟩))↔t=h m n x) ∧
 (∀n,∀x∈ball (0:V) 1∩{z|0<z 0},x∈U m n→∃hit:q m (x,h m n x)∈K n,
  (N.product (u n (actualFillingDoubleIncl (d n) true ⟨q m (x,h m n x),hit⟩),q m (x,h m n x))).val=Xw m.2 (c30rTod5LiftArmScreen (ctr m)+ε m • actualTwoRatioRindlerShape μ ν κ (actualAxisRepack.symm (h m n x,x)))))) ∧
 ∀ρ∈Ioc (0:ℝ) width,∀ᶠ n in atTop,∀m∈J₀,∀x:V,(s n,((ctr m).1+ε m*x 1,(ctr m).2+ε m*x 2))∈closedBall (m.1.val,ctr m) (c₀ m)→ε m*x 0=ρ→
 x∈ball (0:V) 1∩{z|0<z 0} ∧ x∈U m n ∧ c30rTod6EveryOriginalBaseNormalOfThisActualFiniteMeridianHasSmallLapse Qe (Xw m.2) μ ν κ (ε m) (ctr m) (s n) (h m n) x η:=by
 classical
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 intro es b₀ B η buffer bp pp buf Z₀
 obtain ⟨k,Xw,σ,μ,ν,sg,ss,mp,np,mn,actEq,usable,book⟩:=physical
 obtain ⟨lo,low,pay⟩:=c30rTod6CompatibleAllBandProofLA1 N Qe e a targets disj i l κ kp X₀ phase travel gap es b₀
 obtain ⟨J₀,ε,c₀,width,wp,wb,selected,cover⟩:=c30rTod6_the_original_finite_angular_selection_sees_all_its_fixed_positive_spheres_in_the_same_genuine_punctured_chamber_and_on_the_same_retained_native_solution Qe N (e i) (c30rTod6NativeFiniteClockPhase phase.action phase.ang σ) (fun m=>k m.2) (fun m=>Xw m.2) κ μ ν B σ lo (fun m=>(usable m.2).1) (book B lo bp low) η buffer pp buf
 refine ⟨k,Xw,σ,μ,ν,lo,width,J₀,ε,c₀,sg,ss,mp,np,mn,low,wp,wb,fun m hm=>(selected m hm).1,cover,usable,?_⟩
 intro act
 refine ⟨actEq,?_⟩
 intro b c outer φ grows late anti one X L A R δ dp W old terminal base side scale K d D C Z
 letI(n:ℕ):ChartedSpace V (D n):=(C n).sameChartedSpace (d n)
 letI(n:ℕ):IsManifold CutModel ∞ (D n):=(C n).sameDoubleIsManifold (d n)
 intro _ _ A' F j charts tags eqn s sb ref u sol lor bounded θ ctr q h U
 have one(m:Z₀)(hm:m∈J₀):((∀n,ContDiffOn ℝ ∞ (h m n) (U m n) ∧ ∀x∈U m n,|h m n x|≤B ∧
   ∀t:ℝ,(∃hit:q m (x,t)∈K n,σ*t=u n (actualFillingDoubleIncl (d n) true ⟨q m (x,t),hit⟩))↔t=h m n x) ∧
 (∀n,∀x∈ball (0:V) 1∩{z|0<z 0},x∈U m n→∃hit:q m (x,h m n x)∈K n,
  (N.product (u n (actualFillingDoubleIncl (d n) true ⟨q m (x,h m n x),hit⟩),q m (x,h m n x))).val=Xw m.2 (c30rTod5LiftArmScreen (ctr m)+ε m • actualTwoRatioRindlerShape μ ν κ (actualAxisRepack.symm (h m n x,x))))) ∧ (∀ρ∈Ioc (0:ℝ) width,∀ᶠ n in atTop,∀x:V,(s n,((ctr m).1+ε m*x 1,(ctr m).2+ε m*x 2))∈closedBall (m.1.val,ctr m) (c₀ m)→ε m*x 0=ρ→
 x∈ball (0:V) 1∩{z|0<z 0} ∧ x∈U m n ∧ c30rTod6EveryOriginalBaseNormalOfThisActualFiniteMeridianHasSmallLapse Qe (Xw m.2) μ ν κ (ε m) (ctr m) (s n) (h m n) x η):=by
   obtain ⟨ep,_,ba,w,cb,wsmall,sector,inside⟩:=selected m hm
   obtain ⟨roof,events,lapse⟩:=pay (θ m) (usable m.2).2 (Xw m.2) σ μ ν B (ε m) η ba w m.1.val (ctr m) ss ep sector b c outer φ grows late anti one X L A R δ dp W old terminal base side scale A' F j charts tags eqn s sb ref u sol lor bounded
   refine ⟨⟨roof,events⟩,?_⟩
   intro ρ hρ
   filter_upwards [lapse ρ ⟨hρ.1,hρ.2.trans wsmall⟩,inside (fun n=>b n i) s grows ρ hρ] with n pr pg
   intro x foot height
   obtain ⟨xp,xu⟩:=pg x foot height
   exact ⟨xp,xu,pr x ((closedBall_subset_closedBall cb) foot) height⟩
 refine ⟨fun m hm=>(one m hm).1,?_⟩
 intro ρ hρ
 have all:∀ᶠ n in atTop,∀p:{m:Z₀//m∈J₀},let m:=p.val;∀x:V,(s n,((ctr m).1+ε m*x 1,(ctr m).2+ε m*x 2))∈closedBall (m.1.val,ctr m) (c₀ m)→ε m*x 0=ρ→
 x∈ball (0:V) 1∩{z|0<z 0} ∧ x∈U m n ∧ c30rTod6EveryOriginalBaseNormalOfThisActualFiniteMeridianHasSmallLapse Qe (Xw m.2) μ ν κ (ε m) (ctr m) (s n) (h m n) x η:=
   Filter.eventually_all.mpr (fun p=>(one p.val p.property).2 ρ hρ)
 filter_upwards [all] with n ok
 exact fun m hm=>ok ⟨m,hm⟩
end
end EMClassification.C30RSeatEnds


namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap TopologicalSpace Tod4
  Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford Tod3.StationaryRicci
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
local notation "I₀"=>Icc (0:ℝ) 1

theorem c30rTod6CompatibleAllBandProofLA3
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(a:I→ℝ)
 (targets:∀i,(e i).target=Ioi (a i)×ˢ(univ:Set (Y i)))
 (disj:Pairwise (fun i j=>Disjoint (e i).source (e j).source))
 (i:I)[CompactSpace (Y i)][Nonempty (Y i)][ChartedSpace Ω (Y i)][IsManifold I₂ ∞ (Y i)](l κ:ℝ)(kp:0<κ)
 (X₀:C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))(phase:C30RTod5ActualCommonCapAngularPhase X₀)
 (travel:C30RTod5ActualOldInnerPhysicalTravel N (e i) l κ X₀ phase)
 (P₀:StationaryFlow (Y i))
 (physical:C30RTod6TheRegisteredRindlerEndSuppliesItsWholePhysicalFixedSphereMeridiansOnTheActualNativeOrbitClock N Qe (e i) P₀ phase.action phase.ang κ l)
 (raw:∀x∈H.outside,c30rOriginalF H x<1):
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 ContMDiffOn PC CutModel ∞ (e i).symm (e i).target →
 ∀b₀ B η buffer:ℝ,0≤B→0<η→0<buffer→
 ∃ width:ℝ,0<width ∧ width<buffer ∧
 ∀(b c:ℕ→I→ℝ)(outer:I→Bool)(φ:ℕ→I→ℝ→ℝ),
 Tendsto (fun n=>b n i) atTop atTop→
 (∀n k,b n k+1+Real.log 8<c n k)→(∀n k,StrictAnti (φ n k))→(∀n k,φ n k (b n k)=1)→
 ∀(X:∀n,C30RTod5SamePhysicalCutRadius e (c n) (φ n))(L:ℕ→((ℝ×Ω)≃L[ℝ]V))
 (A:∀n,ActualFillingOriginalInteriorAndTerminalCharts ((X n).radius∘(Subtype.val:c30rTod5SameOriginalCut e (c n)→Q)) Q J Ω)
 (R:∀n,C30RTod5ActualSameTruncationShellRoster (A n) (L n) I)(δ:ℕ→ℝ),(∀n,0≤δ n)→
 ∀(W:∀n,C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe (A n) (L n) (R n) (Icc (δ n) 1))
 (old:ℕ→Bool×Q)(terminal:ℕ→J)(base:∀n,c30rTod5SameOriginalCut e (c n)),
 (∀n k,(R n).side k=Subtype.val ⁻¹' (e k).source)→
 (∀n k,let gap:=(c30rTod5PhysicalDepthGap (outer k) (c n k) (b n k))⁻¹
       let eps:=c30rTod5OriginalRatioScale (outer k) (c n k)
       (R n).hi k=gap*(if outer k then 2*eps else 3*eps/4))→
 let K:=fun n=>c30rTod5SameOriginalCut e (c n)
 let d:=fun n=>(X n).radius∘(Subtype.val:K n→Q)
 let D:=fun n=>ActualFillingDouble (d n)
 let C:=fun n=>(A n).closedWrittenDoubleCover.repackNative (L n)
 letI(n:ℕ):ChartedSpace V (D n):=(C n).sameChartedSpace (d n)
 letI(n:ℕ):IsManifold CutModel ∞ (D n):=(C n).sameDoubleIsManifold (d n)
 let Z:=fun n=>(W n).actualWholePhysicalFill (old n) (terminal n)
 ∀[∀n,T2Space (D n)][∀n,PreconnectedSpace (D n)]
 (A':∀n,ActualSpatialMetricAtlas (D n))(F:∀n,C30RTod5ActualSameFillingSharpFamily (A' n))
 (j:∀n,D n→C30RTod5SignedFillIndex H J),
 (∀n x,(A' n).chart x=(C n).chart (j n x))→(∀n (p:K n),0<d n p→j n (actualFillingDoubleIncl (d n) true p)=.inl (true,p.val))→
 (∀n s,s∈Icc (δ n) 1→∀x y,(F n).G s x y=(Z n).actualTensor s (j n x) y)→
 (∀n p,ContMDiffOn 𝓘(ℝ,V) CutModel ∞ ((A' n).chart p).symm ((A' n).chart p).target)→
 ∀(Roots:ℕ→Type*)(seed:∀n,Roots n)(s:∀n,Roots n→ℝ)(ref:∀n,Roots n→D n)(u:∀n,Roots n→D n→ᵇℝ),
 (∀n f,s n f∈Icc (δ n) 1)→
 (∀n f,C30RTod5ActualNormalizedSharpZero (F n) (ref n f) (s n f) (u n f))→
 (∀n f p z,z∈((A' n).chart p).target→∃L':E≃L[ℝ]E,∀v w,actualFillingPair4 ((F n).G (s n f) p z) v w=graphMinkowskiPair (L' v) (L' w))→
 (∀n f (v:D n),v.val.2.val∈(e i).source ∧ b₀≤(e i v.val.2.val).1→|u n f v|≤B)→
 ∀ρ∈Ioc (0:ℝ) width,∃ N₀:ℕ,∀n≥N₀,∀f:Roots n,∀w:Y i,
 let p:=(e i).symm (-Real.log ρ,w)
 ∃hp:p∈K n,let q:=actualFillingDoubleIncl (d n) true ⟨p,hp⟩
 |(c30rTod2OriginalStationaryComparisonL N Qe (s n f) p)^(1/3:ℝ)/
   Real.sqrt (actualFillingCenteredNativePressure (A' n) ((F n).nativeSharp (s n f)) 0 q
     (u n f∘((A' n).chart q).symm))|<η := by
 classical
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 intro es b₀ B η buffer bp ηp bfp
 have gap (q:Q):c30rOriginalF H (N.product (0,q)).val<1 := raw _ (N.product _).property
 obtain ⟨k,Xw,σ,μ,ν,lo,width,J₀,ε,c₀,_,sq,_,_,_,_,wp,wb,ep,cover,ki,price⟩:=
   c30rTod6CompatibleAllBandProofLA2
      N Qe e a targets disj i l κ kp X₀ phase travel P₀ physical gap es b₀ B η buffer bp ηp bfp
 let act := c30rTod6NativeFiniteClockPhase phase.action phase.ang σ
 obtain ⟨lo',install⟩ :=
   c30rTod6_the_literal_original_positive_page_of_one_actual_sharp_double_produces_the_same_smooth_meridian_height_for_all_filling_and_normal_tests_without_selecting_a_roof
     (J:=J) N Qe e a targets disj i l κ kp X₀ phase travel gap es b₀
 let w := min width (Real.exp (-lo')/2)
 have wpos : 0<w := lt_min wp (by positivity)
 refine ⟨w,wpos,(min_le_left _ _).trans_lt wb,?_⟩
 intro b c outer φ grows late anti one X L A R δ dpos W old terminal base side scale K d B' C Z
 letI (n:ℕ):ChartedSpace V (B' n):=(C n).sameChartedSpace (d n)
 letI (n:ℕ):IsManifold CutModel ∞ (B' n):=(C n).sameDoubleIsManifold (d n)
 intro _ _ A' F j charts tags eqn he Roots seed s ref u sr sol lor bounded ρ rp
 have wr : ρ∈Ioc (0:ℝ) width := ⟨rp.1,rp.2.trans (min_le_left _ _)⟩
 let depth := -Real.log ρ
 have depth' : lo'<depth := by
   have small : ρ<Real.exp (-lo') := (rp.2.trans (min_le_right _ _)).trans_lt (by linarith only [Real.exp_pos (-lo')])
   have read := (Real.log_lt_iff_lt_exp rp.1).mpr small
   dsimp only [depth]
   linarith
 have rad : Real.exp (-depth)=ρ := by simp only [depth,neg_neg,Real.exp_log rp.1]
 choose P source copy readers using fun n=>
   install (b n) (c n) outer (φ n) (late n) (anti n) (one n) (X n) (L n) (A n) (R n) (Icc (δ n) 1) (W n)
     (old n) (terminal n) (base n) (side n) (scale n)
 let Z₀ := ↥I₀×Y i
 let q := fun (m:Z₀) (z:V×ℝ)=>(e i).symm (-Real.log (ε m*z.1 0),act.eval (-z.2)
   ((k m.2).symm ((k m.2) m.2+ε m • (z.1 1,z.1 2))))
 let h := fun (m:Z₀) n (f:Roots n)=>c30rTod6LiteralCorotatingRoofOfAnActualUnchangedPositivePage
   (K n) (actualFillingDoubleIncl (d n) true) (fun v=>u n f v) σ (q m)
 have sI (n:ℕ) (f:Roots n) : s n f∈I₀ := ⟨(dpos n).trans (sr n f).1,(sr n f).2⟩
 let localRoot (n:ℕ) (f:Roots n) (m:Z₀) (mJ:m∈J₀) :=
   readers n (A' n) (F n) (j n) (charts n) (tags n) (eqn n) (s n f) σ (sr n f) (sI n f) sq
     (ref n f) (u n f) (sol n f) (lor n f) B (bounded n f) (k m.2) (ki m.2).2 ((k m.2) m.2) (ε m) (ep m mJ)
 obtain ⟨m₀,mJ,_,_⟩ := cover 0 ⟨le_rfl,zero_le_one⟩ (Classical.choice (inferInstance : Nonempty (Y i)))
 have UC (n:ℕ) (f:Roots n) (p:B' n) : ContDiffOn ℝ 2 ((u n f)∘((A' n).chart p).symm) ((A' n).chart p).target :=
   (contMDiffOn_iff_contDiffOn.mp ((sol n f).1.comp_contMDiffOn (he n p))).of_le (by simp)
 have proved :=
   c30rTod6_the_two_open_positive_annuli_of_the_same_true_physical_surface_control_every_late_native_lapse_in_the_actual_shrinking_clock_family
     N Qe B' A' F P K (fun n=>actualFillingDoubleIncl (d n) true) Roots seed s sI
     (fun n f=>u n f) (fun n f=>(sol n f).2.2.1) UC raw copy (fun n f p pp q qq ext=>(localRoot n f m₀ mJ).1 p q pp qq ext)
     (e i) act (fun m:Z₀=>k m.2) (fun m:Z₀=>Xw m.2) ε (fun m:Z₀=>(k m.2) m.2)
     (fun m:Z₀=>m.1.val) c₀ J₀ (fun n=>b n i) lo lo' σ μ ν κ depth η sq kp depth' ep cover h
     (fun n m mJ x hx t=>(localRoot n (seed n) m mJ).2.1 x hx t)
     (by
       intro f
       obtain ⟨pieces,bd⟩ := price.2 b c outer φ grows late anti one X L A R δ dpos W old terminal base side scale
         A' F j charts tags eqn (fun n=>s n (f n)) (fun n=>sr n (f n)) (fun n=>ref n (f n)) (fun n=>u n (f n))
         (fun n=>sol n (f n)) (fun n=>lor n (f n)) (fun n=>bounded n (f n))
       refine ⟨fun n m mJ=>((pieces m mJ).1 n).1,fun n m mJ x xu=>(((pieces m mJ).1 n).2 x xu).2,
         fun n m mJ=>(pieces m mJ).2 n,?_⟩
       rw [rad]
       exact bd ρ wr)
 obtain ⟨last,lastValid⟩:=proved
 refine ⟨last,?_⟩
 intro n nn f y p
 obtain ⟨pP,rate⟩:=lastValid n nn f y
 obtain ⟨hp,eq⟩:=copy n p pP
 rw [(P n).left_inv pP,eq] at rate
 exact ⟨hp,rate⟩
end
end EMClassification.C30RSeatEnds



namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap TopologicalSpace Tod4
  Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford Tod3.StationaryRicci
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
local notation "I₀"=>Icc (0:ℝ) 1

/-- A direct price on the retained native scalar, rather than a choice of some
positive-page node witnessing a price. The same P is used by the limit graph,
the reference root and the centered physical Ernst quantity. -/
def C30RTod6ActualTwoAnnuliNativeShrinkingBandPrice (J:Type*)
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(i:I)(b₀ B η buffer:ℝ):Prop:=
  letI:=H.actualOrbitChartedSpace
  letI:=H.actualOrbitIsManifold
 ∃ width:ℝ,0<width ∧ width<buffer ∧
 ∀(b c:ℕ→I→ℝ)(outer:I→Bool)(φ:ℕ→I→ℝ→ℝ),
 Tendsto (fun n=>b n i) atTop atTop→
 (∀n k,b n k+1+Real.log 8<c n k)→(∀n k,StrictAnti (φ n k))→(∀n k,φ n k (b n k)=1)→
 ∀(X:∀n,C30RTod5SamePhysicalCutRadius e (c n) (φ n))(L:ℕ→((ℝ×Ω)≃L[ℝ]V))
 (A:∀n,ActualFillingOriginalInteriorAndTerminalCharts ((X n).radius∘(Subtype.val:c30rTod5SameOriginalCut e (c n)→Q)) Q J Ω)
 (R:∀n,C30RTod5ActualSameTruncationShellRoster (A n) (L n) I)(δ:ℕ→ℝ),(∀n,0≤δ n)→
 ∀(W:∀n,C30RTod5PhysicalEndModelsForTheSameRadialRoster N Qe (A n) (L n) (R n) (Icc (δ n) 1))
 (old:ℕ→Bool×Q)(terminal:ℕ→J)(base:∀n,c30rTod5SameOriginalCut e (c n)),
 (∀n k,(R n).side k=Subtype.val ⁻¹' (e k).source)→
 (∀n k,let gap:=(c30rTod5PhysicalDepthGap (outer k) (c n k) (b n k))⁻¹
       let eps:=c30rTod5OriginalRatioScale (outer k) (c n k)
       (R n).hi k=gap*(if outer k then 2*eps else 3*eps/4))→
 let K:=fun n=>c30rTod5SameOriginalCut e (c n)
 let d:=fun n=>(X n).radius∘(Subtype.val:K n→Q)
 let D:=fun n=>ActualFillingDouble (d n)
 let C:=fun n=>(A n).closedWrittenDoubleCover.repackNative (L n)
 letI(n:ℕ):ChartedSpace V (D n):=(C n).sameChartedSpace (d n)
 letI(n:ℕ):IsManifold CutModel ∞ (D n):=(C n).sameDoubleIsManifold (d n)
 let Z:=fun n=>(W n).actualWholePhysicalFill (old n) (terminal n)
 ∀[∀n,T2Space (D n)][∀n,PreconnectedSpace (D n)]
 (A':∀n,ActualSpatialMetricAtlas (D n))(F:∀n,C30RTod5ActualSameFillingSharpFamily (A' n))
 (j:∀n,D n→C30RTod5SignedFillIndex H J),
 (∀n x,(A' n).chart x=(C n).chart (j n x))→(∀n (p:K n),0<d n p→j n (actualFillingDoubleIncl (d n) true p)=.inl (true,p.val))→
 (∀n s,s∈Icc (δ n) 1→∀x y,(F n).G s x y=(Z n).actualTensor s (j n x) y)→
 (∀n p,ContMDiffOn 𝓘(ℝ,V) CutModel ∞ ((A' n).chart p).symm ((A' n).chart p).target)→
 ∀(Roots:ℕ→Type*)(seed:∀n,Roots n)(s:∀n,Roots n→ℝ)(ref:∀n,Roots n→D n)(u:∀n,Roots n→D n→ᵇℝ),
 (∀n f,s n f∈Icc (δ n) 1)→
 (∀n f,C30RTod5ActualNormalizedSharpZero (F n) (ref n f) (s n f) (u n f))→
 (∀n f p z,z∈((A' n).chart p).target→∃L':E≃L[ℝ]E,∀v w,actualFillingPair4 ((F n).G (s n f) p z) v w=graphMinkowskiPair (L' v) (L' w))→
 (∀n f (v:D n),v.val.2.val∈(e i).source ∧ b₀≤(e i v.val.2.val).1→|u n f v|≤B)→
 ∀(P:∀n,OpenPartialHomeomorph Q (D n)),
 (∀n,(P n).source={q:Q|∀t,q∈(e t).source→(e t q).1<b n t})→
 (∀n q (src:q∈(P n).source),∃inK:q∈K n,(P n) q=actualFillingDoubleIncl (d n) true ⟨q,inK⟩)→
 ∀ρ∈Ioc (0:ℝ) width,∀p∈(e i).source,(e i p).1= -Real.log ρ→
 ∀ᶠn:ℕ in atTop,∀f:Roots n,
 |(c30rTod2OriginalStationaryComparisonL N Qe (s n f) ((P n).symm (P n p)))^(1/3:ℝ)/
    Real.sqrt (actualFillingCenteredNativePressure (A' n) ((F n).nativeSharp (s n f)) 0 (P n p)
     (u n f∘((A' n).chart (P n p)).symm))|≤η

theorem c30rTod6CompatibleAllBandProofLA5
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))(a:I→ℝ)
 (targets:∀i,(e i).target=Ioi (a i)×ˢ(univ:Set (Y i)))
 (disj:Pairwise (fun i j=>Disjoint (e i).source (e j).source))
 (i:I)[CompactSpace (Y i)][Nonempty (Y i)][ChartedSpace Ω (Y i)][IsManifold I₂ ∞ (Y i)](l κ:ℝ)(kp:0<κ)
 (X₀:C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))(phase:C30RTod5ActualCommonCapAngularPhase X₀)
 (travel:C30RTod5ActualOldInnerPhysicalTravel N (e i) l κ X₀ phase)
 (P₀:StationaryFlow (Y i))
 (physical:C30RTod6TheRegisteredRindlerEndSuppliesItsWholePhysicalFixedSphereMeridiansOnTheActualNativeOrbitClock N Qe (e i) P₀ phase.action phase.ang κ l)
 (raw:∀x∈H.outside,c30rOriginalF H x<1):
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 ContMDiffOn PC CutModel ∞ (e i).symm (e i).target →
 ∀b₀ B η buffer:ℝ,0≤B→0<η→0<buffer→
 C30RTod6ActualTwoAnnuliNativeShrinkingBandPrice J N Qe e i b₀ B η buffer:=by
 classical
 letI:=H.actualOrbitChartedSpace
 letI:=H.actualOrbitIsManifold
 intro es b₀ B η buffer bp ηp buf
 obtain ⟨width,wp,wb,paid⟩:=
   c30rTod6CompatibleAllBandProofLA3
    (J:=J) N Qe e a targets disj i l κ kp X₀ phase travel P₀ physical raw es b₀ B η buffer bp ηp buf
 refine ⟨width,wp,wb,?_⟩
 intro b c outer φ grows late anti one X L A R δ dp W old terminal base side scale K d D C Z
 letI(n:ℕ):ChartedSpace V (D n):=(C n).sameChartedSpace (d n)
 letI(n:ℕ):IsManifold CutModel ∞ (D n):=(C n).sameDoubleIsManifold (d n)
 intro _ _ A' F j charts tags eqn he Roots seed s ref u sr sol lor bounded P domain inc ρ hρ p ps here
 obtain ⟨n₀,all⟩:=paid b c outer φ grows late anti one X L A R δ dp W old terminal base side scale
   A' F j charts tags eqn he Roots seed s ref u sr sol lor bounded ρ hρ
 let y:Y i:=(e i p).2
 have address:(e i).symm (-Real.log ρ,y)=p:=by rw [←here];exact (e i).left_inv ps
 filter_upwards [eventually_ge_atTop n₀,grows.eventually (eventually_gt_atTop (e i p).1)] with n deep above
 have inside:p∈(P n).source:=by
   rw [domain n]
   intro t qt
   by_cases ti:t=i
   · subst t;exact above
   · exact False.elim ((Set.disjoint_left.mp (disj ti)) qt ps)
 intro f
 obtain ⟨hp,price⟩:=all n deep f y
 obtain ⟨hp',entry⟩:=inc n p inside
 rw [(P n).left_inv inside,entry]
 simpa only [address] using price.le

end
end EMClassification.C30RSeatEnds

namespace EMClassification.Tod4
open Set Filter Function Topology Metric TopologicalSpace ContinuousLinearMap ClassificationInput C30RSeatEnds WedgeEdge
open Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryTransform
open scoped Manifold Topology ContDiff BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω"=>(ℝ×ℝ)
local notation "PC"=>𝓘(ℝ,Ω)
local notation "E"=>SpaceTimeModel
universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace E M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local instance c30rTod6BareRetainedNativeOrbitChartLA {V:ClassificationInput (M:=M) (S:=S)} : ChartedSpace SpaceModel (C30RBase V):=V.actualOrbitChartedSpace
variable (R₀:OriginalC30RSignedDegreeSection H)
local notation "Ix"=>(edgeComponents R₀.sectionSet)
private abbrev c30rTod6BareCountedAngleCarrierLA (rope:OriginalC30RSignedDegreeSection H) (j:edgeComponents rope.sectionSet) := ↥j.val
local notation "EndY"=> (c30rTod6BareCountedAngleCarrierLA R₀)
local notation "Idx"=>(Option Ix)
local notation "Ang"=>(C30RTod5SharpRimAngle EndY)
local notation "Nov"=>(C30RTod5SharpRimVectorModel (I:=Ix))
local notation "Q"=>(C30RBase H)
open Tod3.SpinObstruction.C30RSeatSpin


/-- Consume the actual matched cap once and retain both physical endpoint fields needed by the uncut final graph. -/
theorem c30rTod6CompatibleAllBandProofLA6
    [Fintype Ix]
    (adm N₀:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
    (qa:N₀.electric=Qe.a)(qb:N₀.magnetic=Qe.b)(qψ:N₀.twist=Qe.ψ)
    (J:Type*)(F:ℝ→edgeOf R₀.sectionSet→edgeOf R₀.sectionSet)(i:Ix)[CompactSpace ↥i.val][Nonempty ↥i.val]
    (D:PhysicalReferenceForOneOriginalMark R₀ i)(original:OpenPartialHomeomorph Q (ℝ×↥i.val))
    {old:ActualGraphNativeLogClockCollars Q Idx}(U:C30RTod5OneActualNormalizedInnerRimClock adm (Y:=↥i.val) old (some i))
    (j₀:ℝ→↥i.val→M)(l κ:ℝ)(kp:0<κ)(late:U.cut≤l)
    (book:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) EndY)(same:book.log (some i)=U.chart)(sameCh:U.charted=book.ch (some i))
    (zero:∀s>l,∀y,(N₀.product (0,U.chart.symm (s,y))).val=j₀ s y)
    (sep:Pairwise (fun j k=>Disjoint (book.log j).source (book.log k).source))
    (strong:OriginalAllFourPhysicalCanonicalRimsKeepTheirExactOrdinaryPacketAngularStructureAndTheActualAllTimeMarkedMixedTransport adm Qe R₀ F i D original U.charted U.time.t j₀)
    (raw:∀x∈H.outside,c30rOriginalF H x<1):
    letI:∀k:Idx,ChartedSpace (Nov k) (Ang k):=book.ch
    letI(j:Ix):ChartedSpace Ω (Ang (some j)):=book.ch (some j)
    letI(j:Ix):ChartedSpace Ω ↥j.val:=book.ch (some j)
    ∀(X:C30RTod5FixedNativePhysicalTerminalCapAngles ↥i.val)(phase:C30RTod5ActualCommonCapAngularPhase X),
    OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM} adm N₀ Qe R₀ F i D original U.chart j₀ U.time.t l (book.ch (some i)) κ X phase (book.angle (some i))→
    C30RTod5ActualMatchedInnerCapPaysOldAndActivePhysicalTests (Y:=EndY) N₀ Qe i (book.log (some i)) l κ X phase (book.angle (some i))→
    (∃r>0,∃a>0,∀ρ∈Ioo (0:ℝ) r,∀p∈(book.log (some i)).source,((book.log (some i)) p).1= -Real.log ρ→
       ∀s∈Icc (0:ℝ) 1,∀w:Q→ℝ,a≤(c30rPhysicalReadout N₀ Qe s w p).2.1) ∧
    ∀b₀ B η buffer:ℝ,0≤B→0<η→0<buffer→
       C30RTod6ActualTwoAnnuliNativeShrinkingBandPrice J N₀ Qe book.log (some i) b₀ B η buffer:=by
  classical
  letI:∀k:Idx,ChartedSpace (Nov k) (Ang k):=book.ch
  letI(j:Ix):ChartedSpace Ω (Ang (some j)):=book.ch (some j)
  letI(j:Ix):ChartedSpace Ω ↥j.val:=book.ch (some j)
  intro X phase chosen cap
  have gap(q:Q):c30rOriginalF H (N₀.product (0,q)).val<1:=raw _ (N₀.product _).property
  constructor
  · have floor:=c30rTod6_the_original_matched_choice_of_each_actual_positive_end_itself_pays_the_single_uniform_horizontal_Ernst_denominator_for_all_physical_graphs_at_every_mark
      adm N₀ Qe qa qb qψ R₀ F i D original U.chart j₀ U.time.t l κ kp (book.ch (some i))
      zero X phase (book.angle (some i)) chosen
    simpa only [same] using floor
  · letI:IsManifold PC ∞ ↥i.val:=by
      rcases chosen with ⟨up,T,u,V,nm,model,_⟩|both
      · exact model.2.1
      · have take {Z:Type uM}[TopologicalSpace Z](m:↥i.val≃ₜZ)
             (h:OriginalChosenMixedCapHasBothPhysicalPowerAndFirstJetOnItsSameOldAndInstalledAngularRooms.{_,_,uM,_}
                adm N₀ Qe R₀ i U.chart (book.ch (some i)) l m D κ X phase (book.angle (some i))) : IsManifold PC ∞ ↥i.val:=by
          obtain ⟨η,G,A,_,_,_,_,_,_,_,_,_,_,_,hm,_⟩:=h
          exact hm
        rcases both with full|part
        · obtain ⟨U,b,inc,embedding,h⟩:=full;exact take embedding.isEmbedding.toHomeomorph h
        · exact take (Homeomorph.refl _) part
    letI:IsManifold PC ∞ (Ang (some i)):=inferInstanceAs (IsManifold PC ∞ ↥i.val)
    letI:CompactSpace (Ang (some i)):=inferInstanceAs (CompactSpace ↥i.val)
    letI:Nonempty (Ang (some i)):=inferInstanceAs (Nonempty ↥i.val)
    have registered:=c30rTod6_every_registered_positive_gravity_cap_in_the_same_sharp_filling_has_its_own_fixed_sphere_lapse_book_on_the_actual_native_rotation_clock_before_solving_any_of_its_compact_equations
       R₀ adm N₀ Qe qa qb qψ F i D original U j₀ l κ kp late book same sameCh zero strong gap X phase chosen
    exact c30rTod6CompatibleAllBandProofLA5
       (Y:=Ang) (J:=J) N₀ Qe book.log book.base book.target sep (some i) l κ kp X phase cap.1 D.P registered raw (book.invSmooth (some i))

end
end EMClassification.Tod4

namespace EMClassification.Tod4
open Set Filter Function Topology TopologicalSpace C30RSeatEnds WedgeEdge ClassificationInput
open Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci Tod3.Recovery Tod3.StationaryTransform Tod3.SpinClifford Tod3.SwitchedFlux
open Tod3.SpinObstruction.C30RSeatSpin
open scoped Topology Manifold ContDiff NNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe uM uS
variable {M:Type uM}{S:Type uS}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

def C30RTod6TheGenuineSolvedOldBookAndAllItsChangingSharpFillingsKeepTheFullPhysicalObserverOnTheInnerAndOuterComparisonSpheresOfTheirOneOriginalRoster
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ)  : Prop :=
    let Q:=OrbitSpace H.flow H.outside
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
    ∃ (Qe:ActualNormalizedErnstPotentials H)(adm:RestActualOriginalPhysicalEndReceipt H τ)
      (R:OriginalC30RSignedDegreeSection H),
      adm.orientation=Qe.o ∧ adm.electric=Qe.a ∧ adm.magnetic=Qe.b ∧ adm.twist=Qe.ψ ∧
      (∃k:NNReal,k<1 ∧ LipschitzWith k (normOriginalRestHarmonicSpatialDisplacement adm.u)) ∧
      normOriginalRestHarmonicSpatialDisplacement adm.u 0=0 ∧
      let I:=edgeComponents R.sectionSet
      let Y(i:I):=↥i.val
      let Idx:=Option I
      let Ang:=C30RTod5SharpRimAngle Y
      let Nov:=C30RTod5SharpRimVectorModel (I:=I)
      ∃ fin:Finite I,
      letI:Finite I:=fin
      ∃ (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(D:∀i:I,PhysicalReferenceForOneOriginalMark R i)
        (old:ActualGraphNativeLogClockCollars Q Idx)
        (e:∀i:I,OpenPartialHomeomorph Q (ℝ×Y i))
        (U:∀i:I,C30RTod5OneActualNormalizedInnerRimClock adm (Y:=Y i) old (some i))
        (J₀:∀i:I,ℝ→Y i→M)
        (C:ActualGraphNativeLogClockCollars Q Idx)(N:RestActualOriginalPhysicalEndReceipt H τ)(T:M→ℝ)
        (eAF:OpenPartialHomeomorph Q (ℝ×ActualEndUnitSphere))(k:OpenPartialHomeomorph Q SpaceModel)(r:ℝ)
        (B:C30RTod5ActualSharpFillingRimAtlas («Q»:=Q) Y)(a:Idx→ℝ)(L:(ℝ×(ℝ×ℝ))≃L[ℝ]SpaceModel)
        (κ:I→ℝ)(p₀:Bool×Q)(j₀:(Σ j:Idx,Ang j)),
        C30RTod2LiteralRawCollarsOnTheirActualClockRoster R D old e ∧ N.a=1 ∧
        (∀i,OriginalCountedTerminalFieldsReadOnThisGlobalClocksActualLocalTimeAndZeroSection R P i (D i) (e i) (U i).time.t (J₀ i)) ∧
        (∀i,OriginalAllFourPhysicalCanonicalRimsKeepTheirExactOrdinaryPacketAngularStructureAndTheActualAllTimeMarkedMixedTransport
          adm Qe R P i (D i) (e i) (U i).charted (U i).time.t (J₀ i)) ∧
        ContMDiffOn STModel RModel ∞ T H.outside ∧
        (∀p:H.actualOutsideOpen,N.product.symm p=(T p.val,H.actualOrbitProjection p)) ∧
        (∀p∈H.outside,∀w:TVec p,FutureCausal H.g H.timeDirection p w→
          0<actualStationaryRealTangent (mfderiv STModel RModel T p w)) ∧
        0<r ∧ C30RTod5GenuineHarmonicCartesianAndLogarithmicOuterDomains N k eAF r ∧
        (∀q∈eAF.source,(eAF q).1=Real.log ‖k q‖ ∧ (eAF q).2.val=‖k q‖⁻¹ • k q) ∧
        N.a=adm.a ∧ N.m=adm.m ∧ N.electric=adm.electric ∧ N.magnetic=adm.magnetic ∧
        N.twist=adm.twist ∧ (∀q,N.A.inverseChart q=adm.A.inverseChart q) ∧
        (B.log none).source=eAF.source ∧ (∀q,B.log none q=((eAF q).1,ULift.up (eAF q).2)) ∧
        (∀i:I,B.log (some i)=(U i).chart ∧ B.ch (some i)=(U i).charted) ∧
        (∀i s,s>a (some i)→∀y,(N.product (0,(U i).chart.symm (s,y))).val=J₀ i s y) ∧
        (∀i (p:H.actualOutsideOpen),H.actualOrbitProjection p∈(B.log (some i)).source→
          a (some i)<(B.log (some i) (H.actualOrbitProjection p)).1→T=ᶠ[𝓝 p.val](U i).time.t) ∧
        (∀i,(C.room i:Set Q)=(B.log i).source) ∧
        (∀i,C.depth i=fun q=>(B.log i q).1) ∧ (∀i,C.start i≤a i) ∧
        C30RTod5AllActualCofinalFillingDomainsAndTheirLiteralSignedSwitchScales C B a L ∧
        letI : ∀ i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
        letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Ang none):=B.ch none
        letI (i:I):ChartedSpace (ℝ×ℝ) (Y i):=B.ch (some i)
        ∃ (X:∀i:I,C30RTod5FixedNativePhysicalTerminalCapAngles (Y i))
          (phase:∀i:I,C30RTod5ActualCommonCapAngularPhase (X i))
          (G:C30RTod5IntrinsicPhysicalTerminalAngularFieldsInTheirNativeHeterogeneousModels (V:=Nov) Ang),
        (∀i,0≤κ i ∧ (U i).cut≤a (some i)) ∧
        (∀i,C30RTod5ActualMatchedInnerCapPaysOldAndActivePhysicalTests (Y:=Y) N Qe i
          (B.log (some i)) (a (some i)) (κ i) (X i) (phase i) (B.angle (some i))) ∧
        (∀i,C30RTod5ActualCapHasItsNativeDensitizedAngularCancellation (X i)) ∧
        (∀i,OriginalSameChoiceEndCapFeedsItsActualRetainedAndInstalledPowerAndFirstJets.{_,_,uM}
          adm N Qe R P i (D i) (e i) (U i).chart (J₀ i) (U i).time.t (a (some i))
          (B.ch (some i)) (κ i) (X i) (phase i) (B.angle (some i))) ∧
        (∀i:I,∀s y,G.Γ (some i) s y=(X i).Γ y ∧ G.γ (some i) s y=(X i).γ y ∧
          G.Yfield (some i) s y=(X i).Y y ∧ G.Wfield (some i) s y=(X i).W y) ∧
        (∀s y,G.Γ none s y=1 ∧ G.γ none s y=
          @c30rTod5ActualOuterIntrinsicRoundGram (Ang none) _ (B.ch none) ((Homeomorph.ulift:Ang none≃ₜActualEndUnitSphere):Ang none→ActualEndUnitSphere) y ∧
          G.Yfield none s y=0 ∧ G.Wfield none s y=0) ∧
        (let Iₙ:=𝓘(ℝ,EuclideanSpace ℝ (Fin 2))
         let lift:Ang none≃ₜActualEndUnitSphere:=Homeomorph.ulift
         ContMDiff Iₙ (𝓡 2) ∞ lift ∧ ContMDiff (𝓡 2) Iₙ ∞ lift.symm) ∧
        (letI:Fintype I:=Fintype.ofFinite I
         ∀ δ:ℝ,0<δ→δ≤1→C30RTod6TheActualPhysicalCofinalBandAndItsFiniteEndPricesUseTheSingleGivenOriginalCapAndErnstClock R N Qe D J₀ C B a L κ X phase G p₀ j₀ δ) ∧
        (letI:Fintype I:=Fintype.ofFinite I
         (∀i:I,0<κ i→
           (∃r>0,∃a>0,∀ρ∈Ioo (0:ℝ) r,∀p∈(B.log (some i)).source,(B.log (some i) p).1= -Real.log ρ→
              ∀s∈Icc (0:ℝ) 1,∀w:Q→ℝ,a≤(c30rPhysicalReadout N Qe s w p).2.1) ∧
           ∀b₀ B₀ η buffer:ℝ,0≤B₀→0<η→0<buffer→
             C30RTod6ActualTwoAnnuliNativeShrinkingBandPrice.{uM,uS,uM,uM,uM,uM} (Sigma Ang) N Qe B.log (some i) b₀ B₀ η buffer) ∧
         (∃d>0,∃α>0,∀ρ:I→ℝ,(∀i,ρ i∈Ioo (0:ℝ) d)→
            let M:=⋃i:I,Set.range (fun y:Y i=>(B.log (some i)).symm (-Real.log (ρ i),y))
            IsCompact M ∧ ∀q∈M,∀p:Q,q∈(extChartAt CutModel p).source→∀s∈Icc (0:ℝ) 1,
              α≤graphActualClockSquare (c30rGSharpFromOriginal N Qe p s) (axisRead 0) (c30rTod5OriginalLiftAt H p q 0)) ∧
         ∀floor:ℝ,∃b₀>floor,∀h:Idx→ℝ,b₀<h none→
            let v:=fun a:ActualEndUnitSphere=>k.symm (Real.exp (h none) • a.val)
            let K:=c30rTod5SameOriginalCut B.log h
            IsCompact (Set.range v) ∧ Set.range v⊆K ∧
            (∀q∈Set.range v,0<c30rOldKillingNormAtBase N q ∧ c30rOldKillingNormAtBase N q<1) ∧
            (∀p,p∈Set.range v ↔ p∈(B.log none).source ∧ (B.log none p).1=h none) ∧
            ∀φ:Idx→ℝ→ℝ,C30RTod5SamePhysicalCutRadius B.log h φ→
              (∀i,IsClosed {q:Q|q∈(B.log i).source ∧ h i≤(B.log i q).1})→∀q,
                q∈(K \ interior K) \ Set.range v ↔ ∃j:Idx,j≠none ∧ ∃y:Ang j,(h j,y)∈(B.log j).target ∧ (B.log j).symm (h j,y)=q) ∧
        ∃ (h:Idx→ℝ)(z:H.FarLabel)(zD:H.selectedEnd.ι z.val∈H.outside),
          let K₀:=c30rTod5SameOriginalCut B.log h
          let q₀:=H.actualOrbitProjection ⟨H.selectedEnd.ι z.val,zD⟩
          let b (n:ℕ)(i:Idx):ℝ:=max (C.start i) (max (B.base i) (a i))+(n:ℝ)+1
          let c (n:ℕ)(i:Idx):ℝ:=b n i+1+Real.log 8+1
          (∀i,B.base i<h i) ∧ IsCompact K₀ ∧ q₀∈K₀ ∧
          (let x:=(N.product (0,q₀)).val;H.g x (H.T x) (H.T x)<0) ∧

          ∃(m:ℕ)(f:ℕ→Q→ℝ),
            (∀n,C30RTod5TheActualSolvedPhysicalHeightWithItsOriginalNativePowerBarrierRooms
              N Qe B L (b (n+m)) (c (n+m)) κ G p₀ j₀ q₀ (f n)) ∧
            (∀n,f n q₀=0) ∧
            (∀L:Set Q,IsCompact L→∃A:ℝ,∀ᶠ n in atTop,∀q∈L,|f n q|≤A) ∧
            (∃r₀ H₀:ℝ,1<r₀ ∧ 0≤H₀ ∧
              ∀ᶠ n in atTop,∀q∈c30rTod5SameOriginalCut B.log (c (n+m)),q∈(B.log none).source→
                ‖k q‖∈Ioo r₀ (2*c30rTod5OriginalRatioScale true (c (n+m) none))→|f n q|≤H₀) ∧
            (∀i:I,∃s₀ B₀:ℝ,C.start (some i)<s₀ ∧
              ∀ᶠ n in atTop,∀q∈c30rTod5SameOriginalCut B.log (c (n+m)),q∈(B.log (some i)).source→
                s₀≤(B.log (some i) q).1→
                |f n q|≤(if κ i=0 then B₀+17*(Real.exp (-(B.log (some i) q).1))^(-(1/2:ℝ))
                  else B₀+5*(Real.exp (-s₀))^(1/2:ℝ))) ∧
            letI:=H.actualOrbitIsManifold
            ∃(sub:ℕ→ℕ)(w:Q→ℝ)(σ:Q→H.actualOutsideOpen),
              StrictMono sub ∧ ContMDiff CutModel RModel ∞ w ∧ w q₀=0 ∧
              ContMDiff CutModel STModel ∞ σ ∧
              (∀p,σ p=N.product (w p,p) ∧ H.actualOrbitProjection (σ p)=p ∧
                Tendsto (fun n=>f (sub n) p) atTop (𝓝 (w p)) ∧
                c30rTod5CofinalNativeMaximalAt N Qe 1 p (c30rNativeHeight H w p)) ∧
              (∀p,
                let v:=c30rNativeHeight H w p
                let y:=c30rModelCenter H p
                let G:=c30rSourceMetric N p
                let z:=c30rHeightPoint v y
                let m:=(σ p).val
                let N₀:=(Real.sqrt (stationaryGraphPressure G (c30rHeightSlope v) z))⁻¹
                let n:=mfderiv STModel STModel (c30rSourceRoom N p) z (stationaryGraphNormalCoord G (c30rHeightSlope v) z)
                H.g m n n= -1 ∧
                (∀e:SpaceModel,H.g m n (mfderiv CutModel STModel (c30rLocalGraphInSpacetime N p v) y e)=0) ∧
                -H.g m n (H.T m)=N₀ ∧ 0<N₀) ∧
              ∃ K : RestMassActualOneGraphNativeADMBook H τ N w k,K.hasNativeWindows ∧
                (∀i,∀ε>0,∃d:ℝ,∀q∈(U i).chart.source,d<((U i).chart q).1→|K.N q|<ε) ∧
                0<N.sameADMMass ∧ Nonempty I ∧
                (∀q,0<K.N q ∧ K.N q<1) ∧
                ∀x∈H.outside,
                  let fₓ:=c30rOriginalF H x
                  let U₀:ℂ:=(1-knActualRawPhysicalMarkedErnst H N x)/2
                  fₓ<1 ∧ 0<U₀.re ∧ (∀l∈Icc (0:ℝ) 1,0<1-l*fₓ) ∧
                    ∀s∈Icc (0:ℝ) 1,0<Complex.normSq ((s:ℂ)+(1-(s:ℂ))*U₀)



theorem c30rTod6_the_actual_unit_roster_and_its_unchanged_prior_solution_pay_the_inner_and_outer_observers_before_any_shrinking_parameter_root_or_final_graph
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ)
    (book:C30RTod6TheSameActualSolvedOldBookGeneratesEveryCofinalSharpBandBeforeSelectingAnyParameterRoot H core z₀ τ) : C30RTod6TheGenuineSolvedOldBookAndAllItsChangingSharpFillingsKeepTheFullPhysicalObserverOnTheInnerAndOuterComparisonSpheresOfTheirOneOriginalRoster H core z₀ τ:=by
  classical
  let Q:=OrbitSpace H.flow H.outside
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  letI:IsManifold CutModel ∞ Q:=H.actualOrbitIsManifold
  letI:Fact (Module.finrank ℝ SpaceModel=2+1):=⟨finrank_euclideanSpace_fin⟩
  obtain ⟨Qe,adm,R,oe,ae,be,te,lip,d0,fin,P,D,old,e,U,J₀,C,N,T,eAF,k,r,B,a,L,κ,p₀,j₀,
    raw,unit,phys,strong,tS,tRead,tf,rp,AF,rad,na,nm,ne,nb,nt,ni,src,rd,logs,zeroN,innerGerm,rooms,depth,late,dom,
    X,phase,G,kp,owns,cancel,own,ins,out,polar,filled,solved⟩:=book
  let I:=edgeComponents R.sectionSet
  let Y(i:I):=↥i.val
  let Idx:=Option I
  let Ang:=C30RTod5SharpRimAngle Y
  let Nov:=C30RTod5SharpRimVectorModel (I:=I)
  letI:Finite I:=fin
  letI:Fintype I:=Fintype.ofFinite I
  letI:∀i:Idx,ChartedSpace (Nov i) (Ang i):=B.ch
  letI(i:I):ChartedSpace (ℝ×ℝ) (Y i):=B.ch (some i)
  refine ⟨Qe,adm,R,oe,ae,be,te,lip,d0,fin,P,D,old,e,U,J₀,C,N,T,eAF,k,r,B,a,L,κ,p₀,j₀,
    raw,unit,phys,strong,tS,tRead,tf,rp,AF,rad,na,nm,ne,nb,nt,ni,src,rd,logs,zeroN,innerGerm,rooms,depth,late,dom,
    X,phase,G,kp,owns,cancel,own,ins,out,polar,filled,?_,solved⟩
  obtain ⟨h,z,zD,early,Kc,qi,calm,m,f,sol,zeroF,compact,far,inner,sub,w,σ,subm,ws,wzero,σS,graphs,geom,K,tag,trace,mass,inh,bound,deform⟩:=solved
  have gap(x:M)(hx:x∈H.outside):c30rOriginalF H x<1:=(deform x hx).1
  have sep:Pairwise (fun j l=>Disjoint (B.log j).source (B.log l).source):=by
    intro x y neq
    rw [←rooms x,←rooms y]
    exact C.separate x y neq
  letI:T2Space (ActualS1OriginalLabel H):=H.original_exterior_actual_separated_completion_is_Hausdorff
  have parts:=H.the_intrinsic_finite_edge_of_the_genuine_marked_section_has_a_finite_family_of_pairwise_disjoint_compact_open_connected_components_read_in_the_original_label_space R.sectionSet R.mixed
  letI(i:I):CompactSpace (Y i):=by
    obtain ⟨y,hy⟩:=i.property
    exact isCompact_iff_compactSpace.mp (hy ▸ ((parts.2.1 y).2.1))
  letI(i:I):Nonempty (Y i):=by
    obtain ⟨x,hx⟩:=i.property
    exact ⟨⟨x,(show connectedComponent x=i.val from hx) ▸ mem_connectedComponent⟩⟩
  refine ⟨?_,?_,?_⟩
  · intro i pos
    exact c30rTod6CompatibleAllBandProofLA6
      R adm N Qe (ne.trans ae) (nb.trans be) (nt.trans te) (Sigma Ang) P i (D i) (e i) (U i) (J₀ i)
      (a (some i)) (κ i) pos (kp i).2 B (logs i).1 (logs i).2.symm (zeroN i) sep (strong i) gap (X i) (phase i) (own i) (owns i)
  · have events(i:I)(t:ℝ)(ht:a (some i)<t)(y:Y i):(N.product (0,(B.log (some i)).symm (t,y))).val=J₀ i t y:=by
      rw [(logs i).1];exact zeroN i t ht y
    have yt(i:I)(t:ℝ)(ht:a (some i)<t)(y:Y i):(t,y)∈(B.log (some i)).target:=by
      rw [(logs i).1,(U i).target]
      exact ⟨((U i).deep.trans_le (kp i).2).trans ht,mem_univ _⟩
    have germ(i:I)(t:ℝ)(ht:a (some i)<t)(y:Y i):
        T=ᶠ[𝓝 (N.product (0,(B.log (some i)).symm (t,y))).val] (U i).time.t:=by
      let E:=B.log (some i)
      let p:=E.symm (t,y)
      have rr:(0,p)=(T (N.product (0,p)).val,H.actualOrbitProjection (N.product (0,p))):=
        (N.product.symm_apply_apply (0,p)).symm.trans (tRead (N.product (0,p)))
      have proj:H.actualOrbitProjection (N.product (0,p))=p:=(congrArg Prod.snd rr).symm
      apply innerGerm i (N.product (0,p))
      · rw [proj];exact E.map_target (yt i t ht y)
      · rw [proj];change a (some i)<(E (E.symm (t,y))).1
        rw [E.right_inv (yt i t ht y)];exact ht
    have data(i:I):OriginalCountedEventHasUniformAllTimeCanonicalInverseClock Qe (U i).time.t (J₀ i):=by
      apply (c30rTod5_one_fixed_canonical_terminal_and_its_late_original_zero_reads_pay_the_entire_actual_inverse_clock_price
          adm N Qe R P i (D i) old (some i) (e i) (U i) (J₀ i) (a (some i)) (kp i).2 T tS tRead (zeroN i) ?_ (strong i)).1
      intro t ht y
      have actual:=germ i t ht y
      rwa [(logs i).1] at actual
    exact c30rTod6_one_actual_positive_pressure_controls_the_whole_original_compact_union_of_the_true_marked_inner_spheres_at_all_sharp_parameters_before_the_filling_and_the_sphere_radii_are_chosen
      N Qe (fun i:I=>B.log (some i)) (fun i=>a (some i)) T (fun i=>(U i).time.t) tS
      (fun t q=>((congrArg Prod.fst ((N.product.symm_apply_apply (t,q)).symm.trans (tRead (N.product (t,q))))).symm))
      J₀ yt events germ data
  · intro floor
    apply c30rTod6_the_full_timelike_original_harmonic_sphere_and_only_the_original_inner_marks_partition_the_real_boundary_of_every_genuine_cut_above_one_early_depth
      N N Qe k eAF r floor AF (fun p h=>(rad p h).1) B.log none src (fun q=>congrArg Prod.fst (rd q)) sep
    intro p
    change c30rOriginalF H (c30rSourceRoom N p (c30rBaseOrigin H p))<1
    rw [c30rStationaryBaseEventReallyZero N p]
    exact gap _ (N.product (0,p)).property

theorem c30rTod6_the_bare_original_exterior_itself_keeps_its_old_unit_solution_every_actual_sharp_band_and_the_joint_four_end_boundary_prices_for_its_own_zero_graph_extraction
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel)(τ:ℝ) :
    ∃(Q₀:ActualNormalizedErnstPotentials H)(D:RestActualOriginalPhysicalEndReceipt H τ),
      D.orientation=Q₀.o ∧ D.electric=Q₀.a ∧ D.magnetic=Q₀.b ∧ D.twist=Q₀.ψ ∧
      let H' := knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
      H'.g=H.g ∧ H'.F=H.F ∧ H'.T=(fun x=>D.a⁻¹ • H.T x) ∧
      H'.selectedEnd.ι=H.selectedEnd.ι ∧ H'.cut.inclusion=H.cut.inclusion ∧ H'.endCount=H.endCount ∧ H'.outside=H.outside ∧
      NormalizesAtEnd H' 1 ∧
      (∀τ' (D':RestActualOriginalPhysicalEndReceipt H' τ'),D'.a=1) ∧
      C30RTod6TheGenuineSolvedOldBookAndAllItsChangingSharpFillingsKeepTheFullPhysicalObserverOnTheInnerAndOuterComparisonSpheresOfTheirOneOriginalRoster H'
        (show H'.OriginalMarkedCofinalCore from core) (show H'.FarLabel from z₀) τ  :=by
  obtain ⟨Q₀,D,oe,ea,eb,et,gg,ff,tt,far,cut,cnt,doc,one,every,book⟩:=
    c30rTod6_the_bare_physical_exterior_in_its_actual_ADM_unit_clock_carries_one_solved_old_book_and_every_registered_positive_cofinal_filling_with_its_real_material_end_prices H core z₀ τ
  let H':=knActualInputAtPositiveMarkedStationaryClock H D.a⁻¹ (inv_pos.mpr D.a0)
  exact ⟨Q₀,D,oe,ea,eb,et,gg,ff,tt,far,cut,cnt,doc,one,every,c30rTod6_the_actual_unit_roster_and_its_unchanged_prior_solution_pay_the_inner_and_outer_observers_before_any_shrinking_parameter_root_or_final_graph H'
    (show H'.OriginalMarkedCofinalCore from core) (show H'.FarLabel from z₀) τ book⟩
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_actual_unit_roster_and_its_unchanged_prior_solution_pay_the_inner_and_outer_observers_before_any_shrinking_parameter_root_or_final_graph
#print axioms EMClassification.Tod4.c30rTod6_the_bare_original_exterior_itself_keeps_its_old_unit_solution_every_actual_sharp_band_and_the_joint_four_end_boundary_prices_for_its_own_zero_graph_extraction
