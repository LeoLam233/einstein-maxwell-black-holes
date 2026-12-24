import integration_tod3.RestActualOriginalKomarSmooth
import Mathlib.Topology.Order.IntermediateValue

namespace EMClassification.Tod4
open Set Function Filter Topology Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

variable {M:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][IsManifold STModel ∞ M]

/-- An actual exterior orientation is locally constant when read
in a single physical ambient chart. Its restriction to the same
connected positive part of a signed room therefore uses one sign
for both Faraday and the original d(Killing flat), without
assigning an orientation to a fictitious horizon point. -/
theorem c30rTod5_an_actual_connected_positive_material_room_has_one_fixed_sign_of_the_same_original_orientation
    {Z:Type*}[TopologicalSpace Z]
    {D:Set M}(o:ActualOrientationOn D)(p:M)
    (f:Z→SpaceTimeModel)(U:Set Z)(hU:IsPreconnected U)(fc:ContinuousOn f U)
    (write:MapsTo f U ((extChartAt STModel p).target∩(extChartAt STModel p).symm ⁻¹' D))
    (x₀:Z)(hx₀:x₀∈U):
    let s:=o.sign p (f x₀)
    (s=1 ∨ s= -1) ∧ ∀x∈U,o.sign p (f x)=s :=by
  let g:=o.sign p∘f
  have gc:ContinuousOn g U:=(o.continuous p).comp fc write
  have sign(x:Z)(hx:x∈U):g x=1∨g x= -1:=o.sign_unit p _ (write hx).1 (write hx).2
  have interval:OrdConnected (g '' U):=(hU.image g gc).ordConnected
  refine ⟨sign x₀ hx₀,?_⟩
  intro x hx
  change g x=g x₀
  rcases sign x hx with ep|en <;> rcases sign x₀ hx₀ with hp|hn
  · exact ep.trans hp.symm
  · have ui : (-1:ℝ)∈g '' U:=⟨x₀,hx₀,hn⟩
    have uj : (1:ℝ)∈g '' U:=⟨x,hx,ep⟩
    obtain ⟨z,hz,hzero⟩:=(interval.out ui uj (show (0:ℝ)∈Icc (-1:ℝ) 1 by norm_num))
    rcases sign z hz with pos|neg
    · linarith only [hzero,pos]
    · linarith only [hzero,neg]
  · have ui : (-1:ℝ)∈g '' U:=⟨x,hx,en⟩
    have uj : (1:ℝ)∈g '' U:=⟨x₀,hx₀,hp⟩
    obtain ⟨z,hz,hzero⟩:=(interval.out ui uj (show (0:ℝ)∈Icc (-1:ℝ) 1 by norm_num))
    rcases sign z hz with pos|neg
    · linarith only [hzero,pos]
    · linarith only [hzero,neg]
  · exact en.trans hn.symm

/-- This is the signed smooth tensor field used for both physical
dual rows. It equals the original orientation-dependent Hodge tensor
on the entire genuine positive side by its literal same-limb sign. -/
theorem c30rTod5_one_fixed_actual_positive_room_orientation_extends_the_literal_physical_dual_in_its_same_signed_written_coordinates
    {Z:Type*}[NormedAddCommGroup Z][NormedSpace ℝ Z]
    {D:Set M}(o:ActualOrientationOn D)(g B:MetricField M)(p:M)
    (lor:LorentzSignature g)(metric:SmoothTwoTensor g)(field:SmoothTwoTensor B)
    (f:Z→SpaceTimeModel)(V U:Set Z)(sub:U⊆V)
    (ff:ContDiffOn ℝ ∞ f V)(valid:MapsTo f V (extChartAt STModel p).target)
    (conn:IsPreconnected U)
    (dom:MapsTo f U ((extChartAt STModel p).target∩(extChartAt STModel p).symm ⁻¹' D))
    (x₀:Z)(hx₀:x₀∈U):
    ∃ L:Z→Matrix Ix4 Ix4 ℝ,
      (∀i j,ContDiffOn ℝ ∞ (fun z=>L z i j) V) ∧
      ∀z∈U,L z=coordTensor (actualOrientedDual o g B) p (f z) :=by
  let s:=o.sign p (f x₀)
  have sig:=c30rTod5_an_actual_connected_positive_material_room_has_one_fixed_sign_of_the_same_original_orientation
    o p f U conn (ff.continuousOn.mono sub) dom x₀ hx₀
  let L(z:Z):Matrix Ix4 Ix4 ℝ:=fun i j=>s*hodgeTwo (coordTensor g p) (coordTensor B p) (f z) i j
  refine ⟨L,?_,?_⟩
  · intro i j
    apply contDiffOn_const.mul
    have h:=rest_mass_actual_hodge_native_slots_smooth (extChartAt STModel p).target
      (coordTensor g p) (coordTensor B p)
      (fun a b=>actualWrittenMetric_coefficient_contDiffOn g metric p a b)
      (fun a b=>actualWrittenMetric_coefficient_contDiffOn B field p a b)
      (fun y h=>actualWritten_lorentz_det_negative g lor p h) i j
    exact h.comp ff valid
  · intro z hz
    ext i j
    change s*hodgeTwo (coordTensor g p) (coordTensor B p) (f z) i j=
      coordTensor (actualOrientedDual o g B) p (f z) i j
    rw [actualOrientedDual_chart_receipt o g B lor p _ (dom hz).1 (dom hz).2 i j,sig.2 z hz]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_an_actual_connected_positive_material_room_has_one_fixed_sign_of_the_same_original_orientation
#print axioms EMClassification.Tod4.c30rTod5_one_fixed_actual_positive_room_orientation_extends_the_literal_physical_dual_in_its_same_signed_written_coordinates
