import C30RTod6TheOneActualFamilyOfPuncturedMaximalFiniteObserversPaysItsPhysicalBaseLapseUniformlyFromItsOwnReflectedPressureWithoutAnySuppliedHolderModulus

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
structure C30RTod6OneMeasuredSignedRimBox where
 G:ℝ→Cov2
 U:Set (ℝ×E)
 openU:IsOpen U
 smooth:∀i j,ContDiffOn ℝ ∞ (fun q:ℝ×E=>G q.1 q.2 i j) U
 det:∀q∈U,(G q.1 q.2).det<0
 sym:∀q∈U,(G q.1 q.2).transpose=G q.1 q.2
 lor:∀q∈U,∃A:E≃L[ℝ]E,∀v w,actualFillingPair4 (G q.1 q.2) v w=graphMinkowskiPair (A v) (A w)
 c:ℝ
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

abbrev C30RTod6OneMeasuredSignedRimBox.RealHalf (b:C30RTod6OneMeasuredSignedRimBox):=
 C30RTod6ActualFiniteComparisonHalfGraph b.G b.U b.z b.d b.m b.slope b.L

/-- The true parameter, event, three native gradients and original geodesic
radius of the extracted cut are read in one and the same limiting graph. -/
def C30RTod6OneMeasuredSignedRimBox.Reads (b:C30RTod6OneMeasuredSignedRimBox)
 {Q:ActualNormalizedErnstPotentials H}(a:C30RTod6ActualFiniteRimJetExtraction Q)(r R ρ:ℝ):Prop:=
 ∃e:b.RealHalf,e.s∈closedBall b.c r ∧ Nonempty
  (C30RTod6ComparisonObserverOnItsActualPositiveHalf e a ρ R b.boost b.factor b.gravity b.spin)

private theorem tod6_one_signed_box_prices_all_measured_limits_even_before_the_sequence_is_chosen
 (Q:ActualNormalizedErnstPotentials H)(b:C30RTod6OneMeasuredSignedRimBox):
 ∃r>0,∃R>0,∃α C:ℝ,0<α ∧ α<1 ∧ 0≤C ∧
 ∀(a:C30RTod6ActualFiniteRimJetExtraction Q)(ρ:ℝ),0≤ρ→b.Reads a r R ρ→
 |c30rTod6OriginalRimObserverLapse Q a.last|≤C*ρ^α:=by
 classical
 obtain ⟨r,rp,R,Rp,all⟩:=c30rTod6_the_actual_finite_comparison_family_has_one_positive_exponent_and_one_uniform_physical_base_lapse_price_at_all_its_own_true_small_spheres
   (I:=b.RealHalf) Q b.G b.U b.openU b.smooth b.det b.sym b.lor b.c b.z b.seam b.here b.time b.d b.m b.slope b.radpos b.pressure b.L
   b.boost b.factor b.gravity b.spin b.boostnon b.factornon b.gravnon b.spinnon
 refine ⟨r,rp,R,Rp,?_⟩
 by_cases filled:∃e:b.RealHalf,e.s∈closedBall b.c r
 · obtain ⟨e₀,e0⟩:=filled
   let f:b.RealHalf→b.RealHalf:=fun e=>if e.s∈closedBall b.c r then e else e₀
   have ok(e:b.RealHalf):(f e).s∈closedBall b.c r:=by
     by_cases he:e.s∈closedBall b.c r
     · simpa only [f,if_pos he] using he
     · simpa only [f,if_neg he] using e0
   obtain ⟨α,C,ap,al,cp,paid⟩:=all f ok
   refine ⟨α,C,ap,al,cp,?_⟩
   rintro a ρ non ⟨e,he,⟨cut⟩⟩
   have eq:f e=e:=by simp only [f,if_pos he]
   exact paid e a ρ non (eq.symm ▸ cut)
 · refine ⟨1/2,0,by norm_num,by norm_num,le_rfl,?_⟩
   rintro a ρ _ ⟨e,he,_⟩
   exact (filled ⟨e,he⟩).elim

/-- Make the common physical cut *before* choosing an exhaustion or one of
its existing positive maximal fillings. At a fixed cut any violating points
may move between angles, ends or parameters. A true C¹ extraction read on
one of the finite material charts suffices; the rate and constants as well
as an independent comparison-lapse limit have been eliminated from the inputs. -/
theorem c30rTod6_one_original_comparison_radius_and_one_eventual_threshold_control_every_existing_filling_and_all_true_finite_end_spheres_using_only_matched_extractions_on_the_measured_reflected_boxes
 {I:Type*}[Finite I](Q:ActualNormalizedErnstPotentials H)(B:I→C30RTod6OneMeasuredSignedRimBox)
 (W:ℝ→ℕ→Type*)(u:∀d n,W d n→C30RTod6OnePhysicalRimObservation M):
 ∃r R:I→ℝ,(∀i,0<r i ∧ 0<R i) ∧
 ∀rad cap η:ℝ,0<rad→0<cap→0<η→
 (∀d,0<d→d<cap→∀(v:ℕ→ℕ),Tendsto v atTop atTop→∀w:∀j,W d (v j),
   ∃(idx:I)(h:ℕ→ℕ)(a:C30RTod6ActualFiniteRimJetExtraction Q),StrictMono h ∧
    (∀ᶠ j in atTop,u d (v (h j)) (w (h j))=a.sample j ∨
     u d (v (h j)) (w (h j))=c30rTod6FlipTheSameRimObserver (a.sample j)) ∧
     (B idx).Reads a (r idx) (R idx) d)→
 ∃d>0,d<rad ∧ d<cap ∧ ∃n₀:ℕ,∀n≥n₀,∀w:W d n,|c30rTod6OriginalRimObserverLapse Q (u d n w)|<η:=by
 classical
 choose r hr R hR α C ha hα hC paid using (fun i:I=>tod6_one_signed_box_prices_all_measured_limits_even_before_the_sequence_is_chosen Q (B i))
 refine ⟨r,R,fun i=>⟨hr i,hR i⟩,?_⟩
 intro rad cap η rp cp ep extract
 have each(i:I):∀ᶠ t:ℝ in 𝓝 0,C i*t^(α i)<η/2:=by
   have co:ContinuousAt (fun t:ℝ=>C i*t^(α i)) 0:=continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr (ha i).le))
   have small:C i*(0:ℝ)^(α i)<η/2:=by rw [Real.zero_rpow (ha i).ne',mul_zero];exact half_pos ep
   exact co.eventually (Iio_mem_nhds small)
 have both:∀ᶠ t:ℝ in 𝓝 0,t<rad ∧ t<cap ∧ ∀i,C i*t^(α i)<η/2:=
   (show ∀ᶠ t:ℝ in 𝓝 0,t<rad from Iio_mem_nhds rp).and ((show ∀ᶠ t:ℝ in 𝓝 0,t<cap from Iio_mem_nhds cp).and (Filter.eventually_all.mpr each))
 obtain ⟨e,e0,near⟩:=Metric.mem_nhds_iff.mp both
 have hd:e/2∈ball (0:ℝ) e:=by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos e0)];exact half_lt_self e0
 obtain ⟨er,ec,ready⟩:=near hd
 let d:=e/2
 have dp:0<d:=half_pos e0
 refine ⟨d,dp,er,ec,?_⟩
 have all:=c30rTod5_every_receding_actual_sample_with_a_strict_limiting_rim_reserve_pays_the_uniform_fixed_comparison
   (W d) (fun n w=>|c30rTod6OriginalRimObserverLapse Q (u d n w)|) (fun _ _=>0) (η/2) η (half_lt_self ep) (by
     intro v vv w
     obtain ⟨i,h,a,mono,same,cut⟩:=extract d dp ec v vv w
     have bound:|c30rTod6OriginalRimObserverLapse Q a.last|≤η/2:=(paid i a d dp.le cut).trans (ready i).le
     have limit:Tendsto (fun j=>c30rTod6OriginalRimObserverLapse Q (a.sample j)) atTop (𝓝 (c30rTod6OriginalRimObserverLapse Q a.last)):=
       c30rTod6_the_actual_comparison_base_lapse_along_receding_counted_finite_cuts_converges_to_the_same_physical_unit_lapse_at_any_spacelike_tilted_first_jet
       Q a.X a.μ a.ν a.k a.g a.O a.velocity a.s a.s₀ a.z a.z₀ a.P a.P₀ a.sc a.zc a.vc a.jet a.os a.hs a.sn
       a.smooth a.phys a.center a.armA a.armB a.xreg a.exterior a.motion a.good a.pressure
     refine ⟨h,|c30rTod6OriginalRimObserverLapse Q a.last|,0,mono,by simpa using bound,?_,tendsto_const_nhds⟩
     apply limit.abs.congr'
     filter_upwards [same] with j hj
     rcases hj with yes|yes
     · rw [yes]
     · rw [yes];symm;change |-c30rGlobalBaseTensor Q _ _ (-(a.sample j).n) (H.T _)|=|-c30rGlobalBaseTensor Q _ _ (a.sample j).n (H.T _)|;simp [c30rTod6FlipTheSameRimObserver])
 apply eventually_atTop.mp
 simpa only [sub_zero,abs_abs] using all

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_one_original_comparison_radius_and_one_eventual_threshold_control_every_existing_filling_and_all_true_finite_end_spheres_using_only_matched_extractions_on_the_measured_reflected_boxes
