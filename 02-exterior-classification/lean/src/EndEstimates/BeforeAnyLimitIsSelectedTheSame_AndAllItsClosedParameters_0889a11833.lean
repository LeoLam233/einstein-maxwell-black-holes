import C30RTod6TheMeasuredAnnuliOfOneRealCompactFillingOnTheOriginalPhysicalPositiveEndPayTheirOwnRadiallyInvertibleGeometricLimitOnOneFixedAngularAndParameterRoom
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge TopologicalSpace Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci
open scoped Topology BigOperators ContDiff Manifold
noncomputable section
set_option autoImplicit false
local notation "E"=>SpaceTimeModel
local notation "V"=>SpaceModel
local notation "Ω"=>(ℝ×ℝ)
local notation "P"=>(ℝ×Ω)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
 [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}
attribute [local irreducible] graphActualClockSquare graphActualTemporalObserver stationaryGraphNormalCoord stationaryGraphPressure

private theorem actualClosedMetricCocoonsTheSameLinearTrap (W:Opens E)(z:V)(z₀:z 0=0)(here:actualAxisRepack.symm (0,z)∈W)(k:ℝ)(kn:0≤k):
 ∃b>0,∀x∈ball z b,∀h:ℝ,|h|≤k*|x 0|→actualAxisRepack.symm (h,x)∈W:=by
 let F:ℝ×V→E:=fun y=>actualAxisRepack.symm (y.1*y.2 0,y.2)
 have sp:Continuous (fun y:ℝ×V=>y.2 0):=(PiLp.continuous_apply 2 (fun _:Ix3=>ℝ) 0).comp continuous_snd
 have fc:Continuous F:=actualAxisRepack.symm.continuous.comp ((continuous_fst.mul sp).prodMk continuous_snd)
 have inc:(Icc (-k) k)×ˢ({z}:Set V)⊆F ⁻¹' (W:Set E):=by
   rintro ⟨a,x⟩ ⟨_,hz⟩
   have e:x=z:=hz
   subst x
   change actualAxisRepack.symm (a*z 0,z)∈W
   rwa [z₀,mul_zero]
 obtain ⟨S,T,_,ot,left,right,box⟩:=generalized_tube_lemma isCompact_Icc isCompact_singleton (W.isOpen.preimage fc) inc
 obtain ⟨b,bp,sub⟩:=Metric.mem_nhds_iff.mp (ot.mem_nhds (right (mem_singleton z)))
 refine ⟨b,bp,?_⟩
 intro x hx h bound
 have get(a:ℝ)(ha:a∈Icc (-k) k):actualAxisRepack.symm (a*x 0,x)∈W:=box (show (a,x)∈S×ˢT from ⟨left ha,sub hx⟩)
 by_cases ex:x 0=0
 · have v:|h|≤0:=by simpa only [ex,abs_zero,mul_zero] using bound
   have vh:h=0:=abs_eq_zero.mp (le_antisymm v (abs_nonneg _))
   simpa only [vh,zero_mul] using get 0 (abs_le.mp (show |(0:ℝ)|≤k by simpa using kn))
 · have a:|h/x 0|≤k:=by rw [abs_div];exact (div_le_iff₀ (abs_pos.mpr ex)).mpr bound
   simpa only [div_mul_cancel₀ _ ex] using get (h/x 0) (abs_le.mp a)


private theorem oneScalarAndFourContinuousSlotsOnTheTrueCompactSiteHaveACommonPositivePrice
 (K:ℝ→Cov2)(T:Set (ℝ×E))(tc:IsCompact T)(tn:T.Nonempty)
 (cont:∀i:Ix4,ContinuousOn (fun w:ℝ×E=>K w.1 w.2 i i) T)(neg:∀w∈T,K w.1 w.2 0 0<0):
 ∃A b:ℝ,0≤A ∧ 0<b ∧ ∀w∈T,b^2≤ -(K w.1 w.2 0 0) ∧ ∀i:Ix4,|K w.1 w.2 i i|≤A:=by
 let t:=fun w:ℝ×E=> -(K w.1 w.2 0 0)
 obtain ⟨lo,hl,low⟩:=tc.exists_isMinOn (f:=t) tn (cont 0).neg
 have lp:0<t lo:=neg_pos.mpr (neg _ hl)
 let f:=fun w:ℝ×E=>∑i:Ix4,|K w.1 w.2 i i|
 have fc:ContinuousOn f T:=continuousOn_finset_sum _ (fun i _=>(cont i).abs)
 obtain ⟨hi,hh,top⟩:=tc.exists_isMaxOn (f:=f) tn fc
 have fp:0≤f hi:=Finset.sum_nonneg (fun i _=>abs_nonneg _)
 refine ⟨f hi,Real.sqrt (t lo),fp,Real.sqrt_pos.mpr lp,?_⟩
 intro w hw
 have low':t lo≤t w:=low hw
 have top':f w≤f hi:=top hw
 refine ⟨(Real.sq_sqrt lp.le).le.trans low',?_⟩
 intro i
 have term:|K w.1 w.2 i i|≤f w:=Finset.single_le_sum (fun k _=>abs_nonneg (K w.1 w.2 k k)) (Finset.mem_univ i)
 exact term.trans top'

/-- Select the event room and diagonal price before any solution, radius,
parameter or subsequence has been selected. The signed metric of the physical
angular point itself supplies both the temporal floor and the coefficient
ceiling uniformly in every trapped graph event and all closed parameters. -/
theorem c30rTod6_the_actual_signed_finite_end_supplies_one_uniform_coefficient_and_future_time_price_for_all_its_trapped_graphs_before_any_limit_is_chosen
 (Q H₀:ℝ→Cov2)(raw:Opens E)(z:V)(z₀:z 0=0)(μ ν:ℝ)
 (geom:c30rTod6TheActualFiniteEndOwnsItsPhysicalCompactnessEntry Q H₀ raw z μ ν):
 let K:=fun s=>actualCoordinatePull (c30rTod6PhysicalNullRelabel μ ν) (Q s)
 ∃(W:Opens E)(A b r:ℝ),actualAxisRepack.symm (0,z)∈W ∧ c30rTod6MeasuredClosedPhysicalChart Q H₀ μ ν raw W ∧
 0≤A ∧ 0<b ∧ 0<r ∧ ∀x∈ball z r,∀v:ℝ,|v|≤|x 0|→let j:=actualAxisRepack.symm (v,x)
   j∈W ∧ ∀s∈Icc (0:ℝ) 1,b^2≤ -(K s j 0 0) ∧ ∀i:Ix4,|K s j i i|≤A:=by
 intro K
 obtain ⟨W,_,io,room,_⟩:=geom 1 0 1 zero_lt_one le_rfl zero_lt_one zero_lt_one (0:NNReal) 0 (by simp)
     0 0 0 0 le_rfl le_rfl le_rfl le_rfl
 let z₄:=actualAxisRepack.symm (0,z)
 obtain ⟨v,vp,sub⟩:=Metric.mem_nhds_iff.mp (W.isOpen.mem_nhds io)
 let patch:Set E:=closedBall z₄ (v/2)
 have pc:IsCompact patch:=isCompact_closedBall _ _
 have pw:patch⊆W:=fun _ h=>sub (lt_of_le_of_lt h (half_lt_self vp))
 let T:Set (ℝ×E):=Icc (0:ℝ) 1×ˢpatch
 have tc:IsCompact T:=isCompact_Icc.prod pc
 have tn:T.Nonempty:=⟨(0,z₄),by exact ⟨by simp,mem_closedBall_self (half_pos vp).le⟩⟩
 have copy:=room
 obtain ⟨_,joint,physical⟩:=copy
 obtain ⟨_,_,liftCont,lifts⟩:=c30rTod6_the_actual_closed_deformation_parameter_has_a_continuous_exact_lift_through_one_smooth_open_real_clock
 let lift:ℝ×E→ℝ×E:=fun w=>(c30rTod6LiftAClosedPhysicalParameter w.1,w.2)
 have lc:Continuous lift:=(liftCont.comp continuous_fst).prodMk continuous_snd
 have sm(i j:Ix4):ContinuousOn (fun w:ℝ×E=>K w.1 w.2 i j) T:=by
   have h:ContinuousOn ((fun w:ℝ×E=>K (c30rTod6ClosedPhysicalClock w.1) w.2 i j)∘lift) T:=
     (joint i j).continuousOn.comp lc.continuousOn (fun _ hw=>pw hw.2)
   apply h.congr
   intro w hw
   change K w.1 w.2 i j=K (c30rTod6ClosedPhysicalClock (c30rTod6LiftAClosedPhysicalParameter w.1)) w.2 i j
   rw [lifts _ hw.1]
 obtain ⟨A,b,af,bp,prices⟩:=oneScalarAndFourContinuousSlotsOnTheTrueCompactSiteHaveACommonPositivePrice
   K T tc tn (fun i=>sm i i) (fun w hw=>((physical w.1 hw.1).2 w.2 (pw hw.2)).2.1)
 let O:Opens E:=⟨ball z₄ (v/2),isOpen_ball⟩
 have oi:z₄∈O:=mem_ball_self (half_pos vp)
 obtain ⟨r,rp,trap⟩:=actualClosedMetricCocoonsTheSameLinearTrap O z z₀ oi 1 zero_le_one
 refine ⟨W,A,b,r,io,room,af,bp,rp,?_⟩
 intro x hx h bound j
 have jo:j∈O:=trap _ hx _ (by simpa using bound)
 have jp:j∈patch:=ball_subset_closedBall jo
 refine ⟨pw jp,?_⟩;intro s hs
 exact prices (s,j) ⟨hs,jp⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_signed_finite_end_supplies_one_uniform_coefficient_and_future_time_price_for_all_its_trapped_graphs_before_any_limit_is_chosen
