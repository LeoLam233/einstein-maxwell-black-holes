import C30RSeatEndsOriginalHorizonHalfRoom
import C30RSeatEndsNativeAngleInverse
import C30RSeatEndsTheSameOriginalGaussianExponentialOfTheLogarithmicallyReachedPhysicalHorizonHasItsOwnNonsingularSignedRoomAndTheExactConstantSurfaceGravityRowR3
open Filter Set Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
local notation "Ω" => (ℝ×ℝ)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]

/-- No sign is assumed in a full room. Obtain it from the genuine finite
axis, the actual outward radial ray, and the original Gaussian inverse.
Both the inverse and the exterior side are in native time/angle coordinates. -/
theorem a_registered_original_gaussian_exponential_with_its_one_positive_entering_ray_has_the_exact_signed_exterior_and_an_open_physical_inverse_in_the_old_time_angular_product
    {C:Type*}[TopologicalSpace C][ChartedSpace Ω C][IsManifold 𝓘(ℝ,Ω) ∞ C]
    (H Q:ClassificationInput (M:=M) (S:=S))(D:Q.outside=H.outside)
    (V:ℝ×C→M)(J:ℝ→ℝ×C→M)(κ t:ℝ)(y:C)(pr:ActualRegularLogGaussianPrice H V J κ t y)
    (axis:∀w,J 0 w=V w)(sheet:∀w,V w∈Q.Hplus)(ray:∀ᶠ r in 𝓝[>] (0:ℝ),J r (t,y)∈H.outside):
    (∀ᶠ z:ℝ×(ℝ×C) in 𝓝 ((0:ℝ),(t,y)),J z.1 z.2∈H.outside ↔ 0<z.1) ∧
    ∃G:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,((0:ℝ),(t,y))∈G.source ∧
        (fun z:ℝ×(ℝ×C)=>J z.1 z.2)=ᶠ[𝓝 ((0:ℝ),(t,y))]G:=by
  classical
  let E:=ℝ×Ω;let e:=chartAt Ω y;let x:E:=(t,e y);let Z:=fun z:E=>(z.1,e.symm z.2)
  let p:=V (Z x);let K:=fun z:ℝ×E=>J z.1 (Z z.2);let c:=extChartAt STModel p
  let g:=fun z:ℝ×E=>c (K z)
  have ey:y∈e.source:=mem_chart_source _ _
  have zy:Z x=(t,y):=Prod.ext rfl (e.left_inv ey)
  obtain ⟨⟨G,O,oo,ox,os,eq,geom⟩,_⟩:=pr
  have enter:∀ᶠ r in 𝓝[>] (0:ℝ),K (r,x)∈Q.outside:=by
    filter_upwards [ray] with r hr;change J r (Z x)∈Q.outside;rwa [zy,D]
  have roomO:∀ᶠ n:ℝ×E in 𝓝 (0,x),n∈O:=oo.mem_nhds ox
  have b:∀ᶠ n:ℝ×E in 𝓝 (0,x),K n∈c.source:=roomO.mono (fun z hz=>(geom z hz).1)
  have arr:ContDiffAt ℝ ∞ g (0,x):=(geom _ ox).2.2.1
  obtain ⟨L,ld⟩:=(geom _ ox).2.2.2.2.1
  have onto:Surjective (fderiv ℝ g (0,x)):=by change Surjective (fderiv ℝ g (0,x));rw [show fderiv ℝ g (0,x)=(L:_→L[ℝ]_) from ld.fderiv];exact L.surjective
  have side:=the_original_visible_horizon_in_a_true_full_rank_material_chart_has_the_whole_positive_radius_half_germ_as_its_own_exterior Q p (sheet _) K x (axis _) (Eventually.of_forall (fun z:E=>by change J 0 (Z z)∈Q.HplusClosed;rw [axis];exact (sheet (Z z)).1)) enter b arr onto
  have native:=the_genuine_written_inverse_at_each_ordinary_material_angle_is_a_true_local_open_inverse_on_the_whole_native_product_not_a_change_of_angular_label (fun z:ℝ×(ℝ×C)=>J z.1 z.2) t y p b ⟨G,os ox,(roomO.mono (fun z hz=>(eq hz).symm))⟩
  refine ⟨?_,native⟩
  let write:=fun z:ℝ×(ℝ×C)=>(z.1,(z.2.1,e z.2.2))
  have wc:ContinuousAt write ((0:ℝ),(t,y)):=continuousAt_fst.prodMk ((continuousAt_fst.comp continuousAt_snd).prodMk ((e.continuousAt ey).comp (continuousAt_snd.comp continuousAt_snd)))
  have an:∀ᶠ z:ℝ×(ℝ×C) in 𝓝 ((0:ℝ),(t,y)),z.2.2∈e.source:=(continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds ey)
  filter_upwards [wc.tendsto.eventually side,an] with z hz zin
  change J z.1 (z.2.1,e.symm (e z.2.2))∈Q.outside ↔ 0<z.1 at hz
  rwa [e.left_inv zin,D] at hz
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_registered_original_gaussian_exponential_with_its_one_positive_entering_ray_has_the_exact_signed_exterior_and_an_open_physical_inverse_in_the_old_time_angular_product
