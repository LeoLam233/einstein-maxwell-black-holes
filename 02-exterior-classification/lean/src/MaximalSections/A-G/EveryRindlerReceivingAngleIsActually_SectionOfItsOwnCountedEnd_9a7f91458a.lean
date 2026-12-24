import C30RTod5TheSameTruePositiveRindlerSheetIdentifiesItsOwnReceivingAngleAndTheRegisteredPhysicalAngularChartSmoothlyR4
import C30RSeatEndsTheTrueCompleteAngularBodyMakesOneFiniteRindlerCoverWithOneActualWidthAndUniformCurvatureAndSharpTwoFieldOrdersForAllOfItsPresentAndOmittedCorners

namespace EMClassification.Tod4
open Set Filter Function Topology ContinuousLinearMap
open C30RSeatEnds Tod3.RestHarmonic Tod3.ChartCovariance Tod3.StationaryRicci ConverseGlue
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M]
  [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => OrbitSpace H.flow H.outside

def c30rTod5RindlerOnTheSameOriginalAngle {C K:Type*}[TopologicalSpace C][TopologicalSpace K]
    (mark:C≃ₜK)(e:OpenPartialHomeomorph K Ω):OpenPartialHomeomorph C Ω:=
  mark.toOpenPartialHomeomorph.trans e

/-- This is the actual clock-zero/literal normal-coordinate registration
case of the receiving-chart theorem. The angle mark can be the identity
on a specimen with missing corners or the exact original label into
the already attained angular body. Its smoothness is paid by the same
stationary product's positive orbit-coordinate inverse, not assumed. -/
theorem c30rTod5_the_real_clock_zero_registration_makes_each_mixed_rindler_receiving_angle_smooth_at_every_label_it_reads
    {C K:Type*}[TopologicalSpace C][ChartedSpace Ω C][TopologicalSpace K]
    (N:RestActualOriginalPhysicalEndReceipt H τ)
    (e:OpenPartialHomeomorph Q (ℝ×C))(low l:ℝ)(low_le:low≤l)
    (target:e.target=Ioi low×ˢ(univ:Set C))
    (smooth:letI:=H.actualOrbitChartedSpace
      ContMDiffOn CutModel (RModel.prod PC) ∞ e e.source ∧
      ContMDiffOn (RModel.prod PC) CutModel ∞ e.symm e.target)
    (mark:C≃ₜK)(G:Ω×K→M)(κ:ℝ){i:K}
    (A:OriginalCountedPhysicalRindlerPatch H G κ i)
    (event:∀s>l,∀y:C,(N.product (0,e.symm (s,y))).val=
      G ((Real.exp (-s),Real.exp (-s)),mark y)):
    let θ:=c30rTod5RindlerOnTheSameOriginalAngle mark A.θ
    let U:=mark ⁻¹' A.near
    U⊆θ.source ∧
    ContMDiffOn PC PC ∞ θ U ∧
    ContMDiffOn PC PC ∞ θ.symm (θ.symm ⁻¹' U ∩ θ.target):=by
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  intro θ U
  have Uo:IsOpen U:=A.open_near.preimage mark.continuous
  have src:U⊆θ.source:=fun y hy=>⟨mem_univ _,A.use hy⟩
  let r:ℝ:=min (Real.exp (-l)) A.ζ/2
  have r0:0<r:=half_pos (lt_min (Real.exp_pos _) A.positive)
  have rA:r<A.ζ:=(half_lt_self (lt_min (Real.exp_pos (-l)) A.positive)).trans_le (min_le_right _ _)
  have rl:r<Real.exp (-l):=(half_lt_self (lt_min (Real.exp_pos (-l)) A.positive)).trans_le (min_le_left _ _)
  let s:ℝ:= -Real.log r
  have sl:l<s:=by
    have q:=Real.log_lt_log r0 rl
    rw [Real.log_exp] at q
    dsimp only [s]
    linarith only [q]
  have rad:Real.exp (-s)=r:=by rw [show -s=Real.log r from neg_neg _,Real.exp_log r0]
  let q:C→Q:=fun y=>e.symm (s,y)
  let J:C→M:=fun y=>(N.product (0,q y)).val
  have tar(y:C):(s,y)∈e.target:=by rw [target];exact ⟨low_le.trans_lt sl,mem_univ _⟩
  have qs:ContMDiff PC CutModel ∞ q:=by
    rw [←contMDiffOn_univ]
    exact smooth.2.comp (contMDiff_const.contMDiffOn.prodMk contMDiff_id.contMDiffOn) (fun y _=>tar y)
  have js:ContMDiff PC STModel ∞ J:=
    (contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp
      (N.productSmooth.comp (contMDiff_const.prodMk qs))
  have same(y:C):(θ y)=A.θ (mark y):=rfl
  have wr(y:C)(hy:y∈U):
      let z:=originalErnstAngularCoordinateLift r r (θ y)
      PhysicalRegularAt A.X z ∧ A.X z=J y:=by
    intro z
    have W:c30rTod5LiftArmScreen (A.θ (mark y))∈A.U:=A.foot _ hy
    have f:z=c30rTod5LiftArmScreen (A.θ (mark y))+r • (eAxis 0+eAxis 1):=by
      simp [z,same,originalErnstAngularCoordinateLift,c30rTod5LiftArmScreen,smul_add,add_assoc,add_comm,add_left_comm]
    have zu:z∈A.O:=f.symm ▸ A.inside _ W r ⟨r0.le,rA.le⟩
    have a:z 0=r:=by simp [z,originalErnstAngularCoordinateLift,eAxis]
    have b:z 1=r:=by simp [z,originalErnstAngularCoordinateLift,eAxis]
    have c:(z 2,z 3)=A.θ (mark y):=by simp [z,same,originalErnstAngularCoordinateLift,eAxis]
    obtain ⟨g,_,h,_,_⟩:=A.positive_room z zu (a.symm ▸ r0) (b.symm ▸ r0)
    refine ⟨g,?_⟩
    rw [a,b,c,A.θ.left_inv (A.use hy)] at h
    exact h.trans (by simpa only [J,q,rad] using (event s sl y).symm)
  have each(y:C)(hy:y∈U):ContMDiffAt PC PC ∞ θ y ∧ ContMDiffAt PC PC ∞ θ.symm (θ y):=by
    let p:=N.product (0,q y)
    let ex:=originalActualExtendOpenSubtype H.actualOutsideOpen p
    obtain ⟨exr,exs,_⟩:=original_actual_extend_open_subtype_value_and_derivative (I:=STModel) H.actualOutsideOpen p
    let pre:M→Q:=fun v=>(N.product.symm (ex v)).2
    let B:M→C:=fun v=>(e (pre v)).2
    have preS:ContMDiffOn STModel CutModel ∞ pre H.outside:=
      (contMDiff_snd.comp N.productInverseSmooth).comp_contMDiffOn exs
    have exRead(x:C):pre (J x)=q x:=by
      change (N.product.symm (ex (N.product (0,q x)).val)).2=q x
      rw [show ex (N.product (0,q x)).val=N.product (0,q x) from exr _,N.product.symm_apply_apply]
    have front:pre (J y)∈e.source:=(exRead y).symm ▸ e.map_target (tar y)
    have Bs:ContMDiffAt STModel PC ∞ B (J y):=
      contMDiff_snd.contMDiffAt.comp (J y) ((smooth.1.contMDiffAt (e.open_source.mem_nhds front)).comp (J y)
        (preS.contMDiffAt (H.actualOutside_isOpen.mem_nhds p.property)))
    have reads(x:C):B (J x)=x:=by
      change (e (pre (J x))).2=x
      rw [exRead,show q x=e.symm (s,x) from rfl,e.right_inv (tar x)]
    exact c30rTod5_one_real_positive_rindler_germ_reads_both_native_smooth_angular_directions_of_the_same_terminal_packet
      θ y (src hy) A.X J B r r (wr y hy).1 js.contMDiffAt Bs
      ((Uo.eventually_mem hy).mono (fun x X=>(wr x X).2)) (Eventually.of_forall reads)
  refine ⟨src,fun y Y=>(each y Y).1.contMDiffWithinAt,?_⟩
  intro z Z
  have w:θ (θ.symm z)=z:=θ.right_inv Z.2
  exact ((w ▸ (each (θ.symm z) Z.1).2) : ContMDiffAt PC PC ∞ θ.symm z).contMDiffWithinAt
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_real_clock_zero_registration_makes_each_mixed_rindler_receiving_angle_smooth_at_every_label_it_reads
