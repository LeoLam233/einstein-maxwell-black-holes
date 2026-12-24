import C30RTod6EachActualRegisteredPositiveCapAlreadyOwnsItsCompleteFixedComparisonSphereProofOnExactlyTheNativeRotationClockAndItsGenuineUncutRimAtlas
import C30RTod6OneFiniteOriginalAngularSelectionSimultaneouslyMeasuresTheTruePuncturedBallAndTheRealRetainedRootForEveryPointOfEveryFixedPositiveComparisonSphere
import C30RTod6TheActualCofinalSequenceOfUnchangedPositiveSharpDoublesConsumesItsFixedSphereBookOnItsOwnLiteralRootWithoutSupplyingOneMoreOpenPageHeightOrMetricEntry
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
theorem c30rTod2_the_same_whole_counted_physical_finite_measurement_keeps_the_exact_smooth_angular_inverse_of_its_own_selected_comparison_sphere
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
 obtain ⟨lo,low,pay⟩:=c30rTod6TheLiteralCofinalNativeRootOfTheActualPhysicalDoubleHasSmallLapseOnItsTrueFixedSphere N Qe e a targets disj i l κ kp X₀ phase travel gap es b₀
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
#print axioms EMClassification.C30RSeatEnds.c30rTod2_the_same_whole_counted_physical_finite_measurement_keeps_the_exact_smooth_angular_inverse_of_its_own_selected_comparison_sphere
