import C30RTod6TheActualClosedParameterFamilyOfRecedingObserversPaysItsOriginalBaseLapseUniformlyAtTheEndParametersWithoutRequiringAnyPhysicalRoomOutsideZeroAndOne

namespace EMClassification.C30RSeatEnds
open Set Filter Function Metric Topology TopologicalSpace Matrix ClassificationInput Tod4 Tod3.SpinWeak Tod3.ChartCovariance Tod3.StationaryRicci Tod3.RestHarmonic Tod3.Recovery
open scoped Topology BigOperators Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M][TopologicalSpace S][ChartedSpace V S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]{H:ClassificationInput (M:=M) (S:=S)}

/-- Original fixed parameter/material angle box. The analytic inputs are its
actual signed metric, the open Lorentz and time room, and the physical wall
and slope/pressure prices. No Hölder exponent, Hölder cost or small lapse
for a limit or for a filling is registered in this box. -/
structure C30RTod6OneClosedPhysicalRimRoom where
 G:ℝ→Cov2
 U:Set (ℝ×E)
 openU:IsOpen ((fun q:ℝ×E=>(c30rTod6ClosedPhysicalClock q.1,q.2)) ⁻¹' U)
 smooth:∀i j,ContDiffOn ℝ ∞ (fun q:ℝ×E=>G (c30rTod6ClosedPhysicalClock q.1) q.2 i j) ((fun q:ℝ×E=>(c30rTod6ClosedPhysicalClock q.1,q.2)) ⁻¹' U)
 det:∀q∈U,q.1∈Icc (0:ℝ) 1→(G q.1 q.2).det<0
 sym:∀q∈U,q.1∈Icc (0:ℝ) 1→(G q.1 q.2).transpose=G q.1 q.2
 lor:∀q∈U,q.1∈Icc (0:ℝ) 1→∃A:E≃L[ℝ]E,∀v w,actualFillingPair4 (G q.1 q.2) v w=graphMinkowskiPair (A v) (A w)
 c:ℝ
 cc:c∈Icc (0:ℝ) 1
 z:V
 seam:z 0=0
 here:(c,actualAxisRepack.symm (0,z))∈U
 time:G c (actualAxisRepack.symm (0,z)) 0 0<0
 d:ℝ
 m:ℝ
 slope:ℝ
 L:NNReal
 radpos:0<d
 pressure:0<m
 boost:ℝ
 factor:ℝ
 gravity:ℝ
 spin:ℝ
 boostnon:0≤boost
 factornon:0≤factor
 gravnon:0≤gravity
 spinnon:0≤spin

abbrev C30RTod6OneClosedPhysicalRimRoom.RealHalf (b:C30RTod6OneClosedPhysicalRimRoom):=
 C30RTod6ActualFiniteComparisonHalfGraph b.G b.U b.z b.d b.m b.slope b.L

/-- The true parameter, event, three native gradients and original geodesic
radius of the extracted cut are read in one and the same limiting graph. -/
def C30RTod6OneClosedPhysicalRimRoom.Reads (b:C30RTod6OneClosedPhysicalRimRoom)
 {Q:ActualNormalizedErnstPotentials H}(a:C30RTod6ActualFiniteRimJetExtraction Q)(r R ρ:ℝ):Prop:=
 ∃e:b.RealHalf,e.s∈closedBall b.c r∩Icc (0:ℝ) 1 ∧ Nonempty
  (C30RTod6ComparisonObserverOnItsActualPositiveHalf e a ρ R b.boost b.factor b.gravity b.spin)

private theorem tod6_closed_endpoint_price_restricts_to_any_smaller_true_positive_half_room
 (Q:ActualNormalizedErnstPotentials H)(A:C30RTod6OneClosedPhysicalRimRoom):
 ∃r>0,∃R>0,R≤A.d/2 ∧ ∃α C:ℝ,0<α ∧ 0≤C ∧
 ∀(a:C30RTod6ActualFiniteRimJetExtraction Q)(ρ:ℝ),0≤ρ→A.Reads a r R ρ→
 |c30rTod6OriginalRimObserverLapse Q a.last|≤C*ρ^α:=by
 classical
 obtain ⟨r,rp,R,Rp,all⟩:=c30rTod6_the_entire_closed_physical_deformation_interval_controls_the_lapse_of_each_original_receding_observer_near_its_own_true_small_sphere_even_at_both_parameter_endpoints
   (I:=A.RealHalf) Q A.G A.U A.openU A.smooth A.det A.sym A.lor A.c A.cc A.z A.seam A.here A.time A.d A.m A.slope A.radpos A.pressure A.L
   A.boost A.factor A.gravity A.spin A.boostnon A.factornon A.gravnon A.spinnon
 let R':=min R (A.d/2)
 have leR:R'≤R:=min_le_left _ _
 refine ⟨r,rp,R',lt_min Rp (half_pos A.radpos),min_le_right _ _,?_⟩
 by_cases filled:∃e:A.RealHalf,e.s∈(closedBall A.c r∩Icc (0:ℝ) 1)
 · obtain ⟨e₀,e0⟩:=filled
   let f:A.RealHalf→A.RealHalf:=fun e=>if e.s∈(closedBall A.c r∩Icc (0:ℝ) 1) then e else e₀
   have inside(e:A.RealHalf):(f e).s∈(closedBall A.c r∩Icc (0:ℝ) 1):=by
      by_cases he:e.s∈(closedBall A.c r∩Icc (0:ℝ) 1)
      · simpa only [f,if_pos he] using he
      · simpa only [f,if_neg he] using e0
   obtain ⟨α,C,ap,_,cp,paid⟩:=all f inside
   refine ⟨α,C,ap,cp,?_⟩
   rintro a ρ non ⟨e,he,⟨cut⟩⟩
   have same:f e=e:=if_pos he
   have wider:C30RTod6ComparisonObserverOnItsActualPositiveHalf e a ρ R A.boost A.factor A.gravity A.spin:=
     {cut with here:=ball_subset_ball leR cut.here,foot:=ball_subset_ball leR cut.foot}
   exact paid e a ρ non (same.symm ▸ wider)
 · refine ⟨1,0,zero_lt_one,le_rfl,?_⟩
   rintro a ρ _ ⟨e,he,_⟩
   exact (filled ⟨e,he⟩).elim

/-- The chart family may be indexed by the actual compact space of
(parameter, angular mark) pairs, not by a finite cover chosen before
the reflected interior radius is known. Select charts *after* the
PDE gives each mark its own radius. A single positive physical cut then
works at every parameter, angle, and angular zero, on all smaller
radii too; neither a Lebesgue number nor a covering by preshrunk
windows is added as input. -/
theorem c30rTod6_the_actual_whole_closed_endpoint_and_angular_body_receives_one_real_comparison_cut_and_a_finite_cover_after_every_true_half_graph_has_its_own_physical_endpoint_jet_radius
 {Z:Type*}[TopologicalSpace Z][CompactSpace Z](Q:ActualNormalizedErnstPotentials H)
 (A:Z→C30RTod6OneClosedPhysicalRimRoom)(parameter:Z→ℝ)(pCont:Continuous parameter)
 (mark:Z→Z→V)(near:Z→Set Z)(neighborhood:∀i,near i∈𝓝 i)
 (ctr:∀i,(A i).c=parameter i)(angCtr:∀i,mark i i=(A i).z)(localMark:∀i,ContinuousAt (mark i) i):
 ∃(I:Finset Z)(r R:Z→ℝ),(∀i,0<r i ∧ 0<R i ∧ R i≤(A i).d/2) ∧
 ∀η cap:ℝ,0<η→0<cap→∃d>0,d<cap ∧ ∀q:Z,∃i∈I,
  q∈near i ∧ parameter q∈closedBall (A i).c (r i) ∧
  (∀ρ∈Icc (0:ℝ) d,∀(x:V)(k t:ℝ),c30rTod6TheFootInTheActualFiniteGraphRoom x=mark i q→
   x 0=ρ*Real.cosh (k*t)→|k|≤(A i).gravity→|t|≤(A i).boost→
   x∈ball (A i).z (R i) ∧ c30rTod6TheFootInTheActualFiniteGraphRoom x∈ball (A i).z (R i) ∧ x 0≤1) ∧
  (∀ρ∈Icc (0:ℝ) d,∀a:C30RTod6ActualFiniteRimJetExtraction Q,(A i).Reads a (r i) (R i) ρ→
     |c30rTod6OriginalRimObserverLapse Q a.last|<η/2):=by
 classical
 choose r rp R Rp small α C ap cp paid using fun i:Z=>tod6_closed_endpoint_price_restricts_to_any_smaller_true_positive_half_room Q (A i)
 let within:=fun i:Z=>{q:Z|q∈near i ∧ parameter q∈ball (A i).c (r i) ∧ mark i q∈ball (A i).z (R i/2)}
 have nb(i:Z):within i∈𝓝 i:=by
   have p₀:parameter i∈ball (A i).c (r i):=by rw [ctr];exact mem_ball_self (rp i)
   have a₀:mark i i∈ball (A i).z (R i/2):=by rw [angCtr];exact mem_ball_self (half_pos (Rp i))
   have chart : ∀ᶠ q:Z in 𝓝 i,q∈near i:=neighborhood i
   exact chart.and ((pCont.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds p₀)).and
     ((localMark i).tendsto.eventually (isOpen_ball.mem_nhds a₀)))
 choose V₀ sub op mem using fun i:Z=>mem_nhds_iff.mp (nb i)
 obtain ⟨I,cover⟩:=isCompact_univ.elim_finite_subcover V₀ op (fun i _=>mem_iUnion.mpr ⟨i,mem i⟩)
 refine ⟨I,r,R,fun i=>⟨rp i,Rp i,small i⟩,?_⟩
 intro η cap hη hcap
 let b:=fun i:Z=>Real.exp ((A i).gravity*(A i).boost)
 have truePrice(i:Z):∀ᶠ ρ:ℝ in 𝓝 0,ρ*b i<R i/2 ∧ ρ*b i<1 ∧ C i*ρ^(α i)<η/2:=by
   have co:ContinuousAt (fun x:ℝ=>x*b i) 0:=continuousAt_id.mul continuousAt_const
   have lp:ContinuousAt (fun x:ℝ=>C i*x^(α i)) 0:=continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr (ap i).le))
   have lo:0*b i<R i/2:=by rw [zero_mul];exact half_pos (Rp i)
   have one:0*b i<1:=by simp
   have e:C i*(0:ℝ)^(α i)<η/2:=by rw [Real.zero_rpow (ap i).ne',mul_zero];exact half_pos hη
   exact (co.eventually (Iio_mem_nhds lo)).and ((co.eventually (Iio_mem_nhds one)).and (lp.eventually (Iio_mem_nhds e)))
 have all:∀ᶠ ρ:ℝ in 𝓝 0,∀i:{i//i∈I},ρ*b i.val<R i.val/2 ∧ ρ*b i.val<1 ∧ C i.val*ρ^(α i.val)<η/2:=
   Filter.eventually_all.mpr (fun i=>truePrice i.val)
 obtain ⟨u,up,below⟩:=Metric.mem_nhds_iff.mp all
 let d:=min (u/2) (cap/2)
 have dp:0<d:=lt_min (half_pos up) (half_pos hcap)
 have du:d<u:=(min_le_left _ _).trans_lt (half_lt_self up)
 refine ⟨d,dp,(min_le_right _ _).trans_lt (half_lt_self hcap),?_⟩
 intro q
 obtain ⟨i,hi,hq⟩:=mem_iUnion₂.mp (cover (mem_univ q))
 obtain ⟨chart,par,foot⟩:=sub i hq
 have chi(ρ:ℝ)(hr:ρ∈Icc (0:ℝ) d):ρ*b i<R i/2 ∧ ρ*b i<1 ∧ C i*ρ^(α i)<η/2:=by
   have inside:ρ∈ball (0:ℝ) u:=by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hr.1];exact hr.2.trans_lt du
   exact below inside ⟨i,hi⟩
 refine ⟨i,hi,chart,ball_subset_closedBall par,?_,?_⟩
 · rintro ρ hr x k t footEq xEq hk ht
   have kt:|k*t|≤(A i).gravity*(A i).boost:=by rw [abs_mul];exact mul_le_mul hk ht (abs_nonneg _) (A i).gravnon
   have ex:Real.exp (k*t)≤b i:=Real.exp_le_exp.mpr ((le_abs_self _).trans kt)
   have en:Real.exp (-(k*t))≤b i:=Real.exp_le_exp.mpr ((neg_le_abs _).trans kt)
   have ch:Real.cosh (k*t)≤b i:=by rw [Real.cosh_eq];linarith only [ex,en]
   have xp:0≤x 0:=xEq.symm ▸ mul_nonneg hr.1 (Real.cosh_pos _).le
   have xup:x 0≤ρ*b i:=xEq.trans_le (mul_le_mul_of_nonneg_left ch hr.1)
   have df:dist x (c30rTod6TheFootInTheActualFiniteGraphRoom x)=x 0:=by
     rw [dist_eq_norm];exact (c30rTod6_the_true_finite_radial_foot_preserves_every_angular_reading_and_its_distance_is_the_actual_radial_slot x xp).2.2
   have dh:dist (c30rTod6TheFootInTheActualFiniteGraphRoom x) (A i).z<R i/2:=footEq.symm ▸ mem_ball.mp foot
   refine ⟨mem_ball.mpr ?_,mem_ball.mpr (dh.trans (half_lt_self (Rp i))),xup.trans (chi ρ hr).2.1.le⟩
   have dd:=dist_triangle x (c30rTod6TheFootInTheActualFiniteGraphRoom x) (A i).z
   rw [df] at dd
   linarith only [dd,dh,xup,(chi ρ hr).1]
 · intro ρ hr a readR
   exact (paid i a ρ hr.1 readR).trans_lt (chi ρ hr).2.2

private theorem sameTrueUnsignedRimNormal (Q:ActualNormalizedErnstPotentials H)(u:C30RTod6OnePhysicalRimObservation M):
 |c30rTod6OriginalRimObserverLapse Q (c30rTod6FlipTheSameRimObserver u)|=|c30rTod6OriginalRimObserverLapse Q u|:=by
 change |-c30rGlobalBaseTensor Q u.s u.y (-u.n) (H.T u.y)|=|-c30rGlobalBaseTensor Q u.s u.y u.n (H.T u.y)|
 simp

/-- Apply the measured uniform smallness to the original moving fillings,
at the one physical cut just selected. Samples are original exterior normal
observations; their allowed reversal is the actual sign change of that same
normal. No second limit of the lapse is part of the data. -/
theorem c30rTod6_the_receding_actual_finite_end_spheres_all_pass_one_threshold_at_a_cut_paid_on_the_same_closed_parameter_and_angular_material_cover
 {Z:Type*}(Q:ActualNormalizedErnstPotentials H)
 (A:Z→C30RTod6OneClosedPhysicalRimRoom)(r R:Z→ℝ)(d η:ℝ)(ηpos:0<η)
 (W:ℕ→Type*)(u:∀n,W n→C30RTod6OnePhysicalRimObservation M)
 (small:∀i:Z,∀a:C30RTod6ActualFiniteRimJetExtraction Q,(A i).Reads a (r i) (R i) d→
   |c30rTod6OriginalRimObserverLapse Q a.last|<η/2)
 (extract:∀v:ℕ→ℕ,Tendsto v atTop atTop→∀w:∀j,W (v j),
   ∃(i:Z)(h:ℕ→ℕ)(a:C30RTod6ActualFiniteRimJetExtraction Q),StrictMono h ∧
   (∀ᶠ j in atTop,u (v (h j)) (w (h j))=a.sample j ∨
    u (v (h j)) (w (h j))=c30rTod6FlipTheSameRimObserver (a.sample j)) ∧
   (A i).Reads a (r i) (R i) d):
 ∃n₀:ℕ,∀n≥n₀,∀w:W n,|c30rTod6OriginalRimObserverLapse Q (u n w)|<η:=by
 classical
 have all:=c30rTod5_every_receding_actual_sample_with_a_strict_limiting_rim_reserve_pays_the_uniform_fixed_comparison
  W (fun n w=>|c30rTod6OriginalRimObserverLapse Q (u n w)|) (fun _ _=>0) (η/2) η (half_lt_self ηpos) (by
    intro v vv w
    obtain ⟨i,h,a,mono,same,cut⟩:=extract v vv w
    have bound:|c30rTod6OriginalRimObserverLapse Q a.last|≤η/2:=(small i a cut).le
    have limit:Tendsto (fun j=>c30rTod6OriginalRimObserverLapse Q (a.sample j)) atTop (𝓝 (c30rTod6OriginalRimObserverLapse Q a.last)):=
      c30rTod6_the_actual_comparison_base_lapse_along_receding_counted_finite_cuts_converges_to_the_same_physical_unit_lapse_at_any_spacelike_tilted_first_jet
       Q a.X a.μ a.ν a.k a.g a.O a.velocity a.s a.s₀ a.z a.z₀ a.P a.P₀ a.sc a.zc a.vc a.jet a.os a.hs a.sn
       a.smooth a.phys a.center a.armA a.armB a.xreg a.exterior a.motion a.good a.pressure
    refine ⟨h,|c30rTod6OriginalRimObserverLapse Q a.last|,0,mono,by simpa using bound,?_,tendsto_const_nhds⟩
    apply limit.abs.congr'
    filter_upwards [same] with j hj
    rcases hj with yes|yes
    · rw [yes]
    · rw [yes];exact (sameTrueUnsignedRimNormal Q (a.sample j)).symm)
 apply eventually_atTop.mp
 simpa only [sub_zero,abs_abs] using all
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_actual_whole_closed_endpoint_and_angular_body_receives_one_real_comparison_cut_and_a_finite_cover_after_every_true_half_graph_has_its_own_physical_endpoint_jet_radius
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_receding_actual_finite_end_spheres_all_pass_one_threshold_at_a_cut_paid_on_the_same_closed_parameter_and_angular_material_cover
