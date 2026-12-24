import C30RTod6AllPositivePointsApproachingTheOriginalFiniteMissingFaceHaveOneTrueMeasuredNormalAngleAndTheSameRadiusWeightedClockFloorForTheirOwnCompactFillingZeros
namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge Tod3.ChartCovariance Tod3.RestHarmonic Tod3.SpinClifford
open TopologicalSpace
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)
variable {M S C:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace C]

private theorem ownCountableRealPositiveRoomsHH
 (D:Opens V)(nd:(D:Set V).Nonempty):
 ∃(z:ℕ→V)(r:ℕ→ℝ),(∀j,0<r j ∧ closedBall (z j) (2*r j) ⊆ (D:Set V)) ∧ (⋃j,ball (z j) (r j))=(D:Set V):=by
 classical
 letI:Nonempty ↥D:=by obtain ⟨x,hx⟩:=nd;exact ⟨⟨x,hx⟩⟩
 have loc(y:↥D):∃r:ℝ,0<r ∧ closedBall y.val (2*r)⊆(D:Set V):=by
   obtain ⟨a,ap,small⟩:=Metric.mem_nhds_iff.mp (D.isOpen.mem_nhds y.property)
   refine ⟨a/3,by linarith only [ap],?_⟩
   intro x hx
   apply small
   exact (Metric.mem_closedBall.mp hx).trans_lt (by linarith only [ap])
 choose r hr small using loc
 let U:↥D→Set V:=fun y=>ball y.val (r y)
 have tot:(D:Set V)⊆⋃y,U y:=fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr ⟨x,hx⟩)⟩
 obtain ⟨ι,cover⟩:=(HereditarilyLindelofSpace.isLindelof (D:Set V)).indexed_countable_subcover U (fun _=>isOpen_ball) tot
 refine ⟨fun j=>(ι j).val,fun j=>r (ι j),fun j=>⟨hr _,small _⟩,Subset.antisymm ?_ cover⟩
 intro x hx
 obtain ⟨j,hx⟩:=mem_iUnion.mp hx
 apply small (ι j)
 exact (Metric.mem_ball.mp hx).le.trans (by linarith only [hr (ι j)])


private theorem compactPositiveNormalizedIntervalHH (K:Set V)(ck:IsCompact K)(ne:K.Nonempty)(pos:∀x∈K,0<x 0):
 ∃lo hi:ℝ,0<lo ∧ 0<hi ∧ ∀x∈K,lo≤x 0 ∧ x 0≤hi:=by
 have ev:Continuous (fun x:V=>x 0):=PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) 0
 obtain ⟨a,ha,lo⟩:=ck.exists_isMinOn (f:=fun x:V=>x 0) ne ev.continuousOn
 obtain ⟨b,hb,hi⟩:=ck.exists_isMaxOn (f:=fun x:V=>x 0) ne ev.continuousOn
 exact ⟨a 0,b 0,pos a ha,pos b hb,fun x hx=>⟨lo hx,hi hx⟩⟩

private theorem sameNativeNormalValueReadsTheSameTrueMeanCurvatureHH (G:Cov2)(j N₁ N₂:V→E)(x:V)(v:N₁ x=N₂ x):
 actualGraphImmersionMaximalGauge G j N₁ x=actualGraphImmersionMaximalGauge G j N₂ x:=by
 simp only [actualGraphImmersionMaximalGauge,actualGraphImmersionNativeK,actualGraphImmersionNativeKField,v]

attribute [local irreducible] chartB graphActualClockSquare graphActualTemporalObserver stationaryGraphNormalCoord stationaryGraphPressure

/-- The clock used to identify positive points of the enlarged compact support is genuinely timelike in every member of the original metric family, before any solution is chosen. The same angle index supplies the countable open annuli and their common normal price. The zero face is not asserted to be timelike. -/
theorem c30rTod6_the_whole_enlarged_support_of_a_true_punctured_end_has_the_same_timelike_metric_clock_on_its_positive_part_as_the_measured_annulus_book_for_all_actual_late_fillings
 (H:ClassificationInput (M:=M) (S:=S))(Q:ActualNormalizedErnstPotentials H)
 (θ:C→OpenPartialHomeomorph C Ω)(X:C→E→M)(g:C→ℝ→Cov2)(O:C→Opens E)(near:C→Set C)
 (κ μ ν B:ℝ)(bnon:0≤B)(source:∀i,near i⊆(θ i).source)
 (book:c30rTod6ThisActualCompactFiniteGravityEndHasOneUniformCentralSlopePrice H Q θ X g O near κ μ ν B):
 ∃τ m:ℝ,0<τ ∧ 1≤m ∧ ∀p₀:C,∃i:C,p₀∈near i ∧ ∀K:Set V,IsCompact K→
 ∃(S₀:Set V)(ε₀:ℝ),IsCompact S₀ ∧ K⊆S₀ ∧ 0<ε₀ ∧ ∀ε∈Ioc (0:ℝ) ε₀,
 let y:=(θ i) p₀
 let G:=fun v=>c30rTod6OriginalPhysicalPositiveZoom (X i) (c30rGlobalSharpTensor Q v) μ ν κ ε y
 let Gc:=fun (x:V)(v:ℝ)=>c30rTod6OriginalPhysicalPositiveZoom (X i) (c30rGlobalSharpTensor Q v) μ ν κ (ε*x 0) (y+ε • (x 1,x 2))
 (∀x∈S₀,0<x 0→∀v∈Icc (0:ℝ) 1,∀t:ℝ,|t|≤B→G v (actualAxisRepack.symm (t,x)) 0 0<0) ∧
 ∀(D:Opens V),(D:Set V).Nonempty→(D:Set V)⊆K→(∀x∈D,0<x 0)→
 ∀(δ:ℝ)(s:ℕ→ℝ)(u:ℕ→V→ℝ)(F:C30RTod6OriginalUncutPhysicalFillingGeometry G s u),0≤δ→(∀n,s n∈Icc δ 1)→
 (∀C₀:Set V,IsCompact C₀→C₀⊆S₀→(∀q∈C₀,0<q 0)→∀ᶠ n in atTop,C₀⊆F.uncut n ∧ ∀q∈C₀,|u n q|≤B)→
 (∀v∈Icc δ 1,∀x∈D,∀t:ℝ,|t|≤B→(v,actualAxisRepack.symm (t,x))∈F.space)→
 (∃a:ℕ→C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s u,
 (⋃j:ℕ,ball (a j).z (a j).R)=(D:Set V) ∧ ∀j,(a j).H=B ∧ (a j).M=m) ∧
 ∀x∈D,
 (∀ᶠ n in atTop,let z:=actualGraphTiltedRepackImmersion (u n) x;let pp:=actualGraphVerticalPhysicalSlope (u n)
   τ/(x 0)^2≤graphActualClockSquare (G (s n)) (axisRead 0) z ∧
   -chartB (G (s n)) z (stationaryGraphNormalCoord (G (s n)) pp z) (graphActualTemporalObserver (G (s n)) (axisRead 0) z)≤m) ∧
 ∀v∈Icc δ 1,∀t:ℝ,|t|≤B→let z:=actualAxisRepack.symm (t,endUnitAxis 0)
   IsUnit ((Gc x v) z).det ∧ ((Gc x v) z).transpose=(Gc x v) z ∧
   (∃T:E≃L[ℝ]E,∀w w',chartB (Gc x v) z w w'=graphMinkowskiPair (T w) (T w')) ∧
   (Gc x v) z 0 0≤ -τ:=by
 classical
 obtain ⟨τ,m,tp,mp,all⟩:=c30rTod6_the_actual_complete_positive_end_gives_the_same_clock_floor_in_every_physical_radius_and_one_angle_for_the_real_compact_zeros_even_as_their_test_points_approach_the_missing_face H Q θ X g O near κ μ ν B source book
 refine ⟨τ,m,tp,mp,?_⟩
 intro p
 obtain ⟨i,hi,atI⟩:=all p
 refine ⟨i,hi,?_⟩
 intro K kc
 obtain ⟨S₀,ε₀,Scomp,inc,ep,A,Ap,forE⟩:=atI K kc
 obtain ⟨_,ε₁,_,_,ep₁,A₁,A₁p,whole⟩:=atI S₀ Scomp
 refine ⟨S₀,min ε₀ ε₁,Scomp,inc,lt_min ep ep₁,?_⟩
 intro ε hpε y G Gc
 have he:ε∈Ioc (0:ℝ) ε₀:=⟨hpε.1,hpε.2.trans (min_le_left _ _)⟩
 have he₁:ε∈Ioc (0:ℝ) ε₁:=⟨hpε.1,hpε.2.trans (min_le_right _ _)⟩
 refine ⟨?_,?_⟩
 · intro x hx px v hv t ht
   obtain ⟨unit,_,_,tim,inv,sz⟩:=(whole ε he₁).1 x hx px v hv t ht
   have low: (x 0)^2*τ≤ -(G v (actualAxisRepack.symm (t,x)) 0 0):=
     (c30rTod6_on_a_true_positive_buffered_radial_interval_all_original_heights_have_actual_time_and_inverse_time_floors_and_bounded_physical_coefficients_from_their_same_recentered_metric_values (X i) (c30rGlobalSharpTensor Q v) μ ν κ ε y x t (x 0) (x 0) τ A₁ px le_rfl le_rfl tp A₁p unit tim inv sz).2.1
   exact neg_pos.mp ((mul_pos (sq_pos_of_pos px) tp).trans_le low)
 intro D nonempty dk pos δ s u F dp sd late admissible
 let sf:∀n,s n∈Icc (0:ℝ) 1:=fun n=>⟨dp.trans (sd n).1,(sd n).2⟩
 obtain ⟨geoo,geof⟩:=forE ε he
 have measured:=geof s u F sf late
 obtain ⟨z,r,small,cover⟩:=ownCountableRealPositiveRoomsHH D nonempty
 have one(j:ℕ):∃a:C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s u,
      a.z=z j ∧ a.R=r j ∧ a.H=B ∧ a.M=m:=by
   let ballc:=closedBall (z j) (2*r j)
   have cb:IsCompact ballc:=isCompact_closedBall _ _
   have rp:0<r j:=(small j).1
   have sb:ballc⊆(D:Set V):=(small j).2
   have ps(x)(hx:x∈ballc):0<x 0:=pos _ (sb hx)
   have mid:z j∈ballc:=mem_closedBall_self (by linarith only [rp])
   obtain ⟨l,h,lp,hp,lr⟩:=compactPositiveNormalizedIntervalHH ballc cb ⟨_,mid⟩ ps
   obtain ⟨N,active⟩:=eventually_atTop.mp (measured ballc cb (sb.trans dk) ps)
   let bound:=(max 1 h)^2*A
   let low:=τ/h^2
   let axis:=l*Real.sqrt τ
   have ap:0<axis:=mul_pos lp (Real.sqrt_pos.mpr tp)
   have lo:0<low:=div_pos tp (sq_pos_of_pos hp)
   have ub:0≤bound:=mul_nonneg (sq_nonneg _) Ap
   let recd:C30RTod6ActualGeometricMeasurementsOnOneOriginalFiniteComparisonAnnulus G δ s u:={
     z:=z j,R:=r j,rp:=rp,first:=N,U:=F.space,openU:=F.openSpace,gS:=F.smooth,gN:=F.det,gSym:=F.sym,gLor:=F.lor,
     H:=B,hp:=bnon,M:=m,mp:=zero_lt_one.trans_le mp,A:=bound,ap:=ub,L:=low,lp:=lo,b:=axis,bp:=ap,
     regular:=fun n hn=>((F.graphS n).of_le (by simp)).mono (fun x hx=>(active n hn x (ball_subset_closedBall hx)).2.1),
     height:=fun n hn x hx=>(active n hn x (ball_subset_closedBall hx)).1,
     room:=by
       intro v hv x hx t ht e
       have xb:x∈ballc:=ball_subset_closedBall hx
       obtain ⟨det,_,_,tf,inv,Gsize⟩:=geoo x (dk (sb xb)) (ps x xb) v ⟨dp.trans hv.1,hv.2⟩ t ht
       obtain ⟨c0,gg,rr⟩:=c30rTod6_on_a_true_positive_buffered_radial_interval_all_original_heights_have_actual_time_and_inverse_time_floors_and_bounded_physical_coefficients_from_their_same_recentered_metric_values (X i) (c30rGlobalSharpTensor Q v) μ ν κ ε y x t l h τ A lp (lr x xb).1 (lr x xb).2 tp Ap det tf inv Gsize
       have aq:axis^2=l^2*τ:=by change (l*Real.sqrt τ)^2=l^2*τ;rw [mul_pow,Real.sq_sqrt tp.le]
       exact ⟨admissible v hv x (sb xb) t ht,c0,aq.symm ▸ gg,rr⟩,
     actual:=by
       intro n hn x hx gn jn pn nz ch
       obtain ⟨_,xu,_,eqn,_,ang⟩:=active n hn x (ball_subset_closedBall hx)
       obtain ⟨_,un,ort,fu,me⟩:=F.intrinsic n x xu
       have eqn':nz x=F.observer n x:=eqn
       have law:=sameNativeNormalValueReadsTheSameTrueMeanCurvatureHH gn jn nz (F.observer n) x eqn'
       refine ⟨?_,?_,?_,ang,law.trans me⟩
       · rw [eqn'];exact un
       · rw [eqn'];exact fu
       · intro w;rw [eqn'];exact ort w }
   exact ⟨recd,rfl,rfl,rfl,rfl⟩
 choose a az ar ah am using one
 refine ⟨⟨a,?_,fun j=>⟨ah j,am j⟩⟩,?_⟩
 · simpa only [az,ar] using cover
 · intro x hx
   have single:=measured ({x}:Set V) isCompact_singleton (singleton_subset_iff.mpr (dk hx)) (fun q hq=>(Set.mem_singleton_iff.mp hq).symm ▸ pos x hx)
   constructor
   · filter_upwards [single] with n hn
     exact (hn x (mem_singleton _)).2.2.2.2
   · intro v hv t ht z
     obtain ⟨de,sy,lor,tf,_,_⟩:=geoo x (dk hx) (pos x hx) v ⟨dp.trans hv.1,hv.2⟩ t ht
     exact ⟨de,sy,lor,tf⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_whole_enlarged_support_of_a_true_punctured_end_has_the_same_timelike_metric_clock_on_its_positive_part_as_the_measured_annulus_book_for_all_actual_late_fillings
