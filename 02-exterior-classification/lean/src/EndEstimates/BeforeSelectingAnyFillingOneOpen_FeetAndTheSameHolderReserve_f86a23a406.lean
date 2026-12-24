import C30RTod6EveryActualNormalizedPositiveMeridianCapAlreadyReachesTheMissingRimOnOneWholeTrueAngularNeighbourhood
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput Tod4 WedgeEdge TopologicalSpace
open scoped Topology BigOperators ContDiff
noncomputable section
set_option autoImplicit false
local notation "V"=>SpaceModel
local notation "Ω"=>(ℝ×ℝ)
local notation "P"=>(ℝ×Ω)

/-- Choose the parameter-angle room and every sufficiently short *physical*
meridian before choosing a filling or a limiting graph. The common bounded
boost determines the actual radial slot and its true angular foot. Thus all
cut-incidence, foot, normalized-radius and Hölder-smallness tests hold
together for every trapped height, not just along an arbitrarily chosen limit. -/
theorem c30rTod6_one_original_parameter_angle_neighbourhood_fits_every_true_bounded_boost_meridian_its_foot_and_its_measured_lapse_reserve_on_all_sufficiently_small_positive_spheres
 (A:C30RTod6OneClosedPhysicalRimRoom)(κ B:ℝ)(non:0≤B)(y:Ω)(small:Opens Ω)(yo:y∈small)
 (center:A.z=c30rTod6ActualRegularAngularPoint (0,y))
 (r tile R α cost η cap:ℝ)(rp:0<r)(tp:0<tile)(Rp:0<R)(ap:0<α)(ηp:0<η)(cp:0<cap):
 ∃(area:Opens (ℝ×Ω))(d:ℝ),(A.c,y)∈area ∧ 0<d ∧ d<cap ∧
 ∀s₀:ℝ,∀θ:Ω,(s₀,θ)∈area→∀ρ∈Ioc (0:ℝ) d,
  (ρ,θ)∈Ioo (0:ℝ) r×ˢ(small:Set Ω) ∧ s₀∈closedBall A.c tile ∧
  cost*ρ^α<η ∧ ∀t:ℝ,|t|≤B→
  let x:=c30rTod6ActualRegularAngularPoint (ρ*Real.cosh (κ*t),θ)
  x∈ball A.z R ∧ c30rTod6TheFootInTheActualFiniteGraphRoom x∈ball A.z R ∧ x 0≤1:=by
 classical
 let Y:=c30rTod6ActualRegularAngularPoint
 let move:=fun a:P×ℝ=>Y (a.1.1*Real.cosh (κ*a.2),a.1.2)
 let foot:=c30rTod6TheFootInTheActualFiniteGraphRoom
 have yc:Continuous Y:=by
   change Continuous (fun p:P=>p.1 • endUnitAxis 0+p.2.1 • endUnitAxis 1+p.2.2 • endUnitAxis 2)
   fun_prop
 have mc:Continuous move:=yc.comp ((continuous_fst.fst.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_snd))).prodMk continuous_fst.snd)
 have fc:Continuous foot:=continuous_id.sub ((EuclideanSpace.proj 0:V→L[ℝ]ℝ).continuous.smul continuous_const)
 have y0:A.z 0=0:=A.seam
 have fix:foot A.z=A.z:=by change A.z-A.z 0 • endUnitAxis 0=A.z;rw [y0,zero_smul,sub_zero]
 let T:Set (P×ℝ):={a|move a∈ball A.z R ∧ foot (move a)∈ball A.z R ∧ move a 0<1 ∧ cost*a.1.1^α<η}
 have rc:Continuous (fun a:P×ℝ=>cost*a.1.1^α):=continuous_const.mul (continuous_fst.fst.rpow_const (fun _=>Or.inr ap.le))
 have op:IsOpen T:=(isOpen_ball.preimage mc).inter ((isOpen_ball.preimage (fc.comp mc)).inter
   ((isOpen_lt (((EuclideanSpace.proj 0:V→L[ℝ]ℝ).continuous).comp mc) continuous_const).inter (isOpen_lt rc continuous_const)))
 have all:({((0,y):P)}:Set P)×ˢIcc (-B) B⊆T:=by
   rintro ⟨q,t⟩ ⟨hq,_⟩
   have e:q=(0,y):=Set.mem_singleton_iff.mp hq;subst q
   have eq:move ((0,y),t)=A.z:=by change Y (0*Real.cosh (κ*t),y)=A.z;rw [zero_mul];exact center.symm
   change move ((0,y),t)∈ball A.z R ∧ foot (move ((0,y),t))∈ball A.z R ∧ move ((0,y),t) 0 < 1 ∧ cost*(0:ℝ)^α<η
   rw [eq,fix,y0,Real.zero_rpow ap.ne',mul_zero]
   exact ⟨mem_ball_self Rp,mem_ball_self Rp,zero_lt_one,ηp⟩
 obtain ⟨U,W,uo,_wo,pu,wt,inc⟩:=generalized_tube_lemma (show IsCompact ({((0,y):P)}:Set P) from isCompact_singleton) isCompact_Icc op all
 obtain ⟨δ,dp,near⟩:=Metric.mem_nhds_iff.mp (uo.mem_nhds (pu (Set.mem_singleton (0,y))))
 let area:Opens (ℝ×Ω):=⟨ball A.c tile×ˢ((small:Set Ω)∩ball y δ),isOpen_ball.prod (small.isOpen.inter isOpen_ball)⟩
 let d:=min (δ/2) (min (r/2) (cap/2))
 have dpos:0<d:=lt_min (half_pos dp) (lt_min (half_pos rp) (half_pos cp))
 have dδ:d<δ:=(min_le_left _ _).trans_lt (half_lt_self dp)
 have dr:d<r:=((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self rp)
 have dcap:d<cap:=((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self cp)
 refine ⟨area,d,⟨mem_ball_self tp,yo,mem_ball_self dp⟩,dpos,dcap,?_⟩
 intro s₀ θ mark ρ hr
 have rad:dist ρ 0<δ:=by simpa only [Real.dist_eq,sub_zero,abs_of_pos hr.1] using hr.2.trans_lt dδ
 have ang:dist θ y<δ:=mark.2.2
 have point:(ρ,θ)∈U:=near (show max (dist ρ 0) (dist θ y)<δ from max_lt rad ang)
 have each(t:ℝ)(ht:|t|≤B):move ((ρ,θ),t)∈ball A.z R ∧ foot (move ((ρ,θ),t))∈ball A.z R ∧ move ((ρ,θ),t) 0<1 ∧ cost*ρ^α<η:=
   inc (show ((ρ,θ),t)∈U×ˢW from ⟨point,wt (abs_le.mp ht)⟩)
 have price:cost*ρ^α<η:=(each 0 (by simpa only [abs_zero] using non)).2.2.2
 refine ⟨⟨⟨hr.1,hr.2.trans_lt dr⟩,mark.2.1⟩,ball_subset_closedBall mark.1,price,?_⟩
 intro t ht x
 have a:=each t ht
 exact ⟨a.1,a.2.1,a.2.2.1.le⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_one_original_parameter_angle_neighbourhood_fits_every_true_bounded_boost_meridian_its_foot_and_its_measured_lapse_reserve_on_all_sufficiently_small_positive_spheres
