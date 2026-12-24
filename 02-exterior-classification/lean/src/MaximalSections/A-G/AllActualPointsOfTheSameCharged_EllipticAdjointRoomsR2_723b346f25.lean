import C30RSeatEndsTheNativeChargedHorizonRoomsOfOneCountedZeroGravityEndRetainThePhysicalPositiveScreenAndTheirOriginalElectricAndMagneticReadingsInThatSameAtlasR2
import C30RTod5TheOneActualChargedGaussianAngularFamilyHasItsOwnFullSupportMeasuredAtlasAndTheSameIntrinsicDriftForEverySmoothTrial
import C30RTod5TheLiteralChargedAngularScreenSuppliesItsSmoothTrueWeightedAdjointCoefficientsAndTheExactRawTwoColumnEquationR2
import C30RTod5EveryTrueAngularPointHasOneRetainedUniformlyEllipticBallWithTheSameOriginalAdjointRowsAndAllSmoothTrialGermsR2

namespace EMClassification.Tod4
open C30RSeatEnds ClassificationInput WedgeEdge Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "E₂" => LabelPlane
local notation "D" => SpaceTimeModel
local notation "I₂" => 𝓘(ℝ,Ω)

variable {M S:Type*} [TopologicalSpace M][ChartedSpace D M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
variable {Y:Type*} [TopologicalSpace Y][T2Space Y][CompactSpace Y][Nonempty Y][SecondCountableTopology Y]
 [MeasurableSpace Y][BorelSpace Y][ChartedSpace Ω Y][IsManifold I₂ ∞ Y]

structure C30RTod5ActualChargedAdjointRoom
    {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×Y→M}(A:(i:Y)→OriginalNativeChargedHorizonRoom H j i)
    (B:C30RTod5ActualChargedMeasuredTrialBook A)(i:Y)(z:E₂) where
  O : Opens E₂
  contains : z∈O
  actual : (O:Set E₂)⊆(B.B.chart i).target
  a : Fin 2→Fin 2→E₂→ℝ
  b : Fin 2→E₂→ℝ
  c : ℝ
  aS : ∀ k l,ContDiff ℝ ∞ (a k l)
  bS : ∀ k,ContDiff ℝ ∞ (b k)
  aRead : ∀x∈O,∀k l,a k l x=c30rTod5NativeAngularWeightedPrincipal (A i).A k l x
  bRead : ∀x∈O,∀k,b k x=c30rTod5NativeAngularWeightedLower (A i).A k x
  sym : ∀x∈O,∀k l,a k l x=a l k x
  pc : 0<c
  cOne : c≤1
  ell : ∀x∈O,∀v:Fin 2→ℝ,c*(∑k,v k^2)≤∑k,∑l,a k l x*v k*v l
  extend : ∀ u:E₂→ℝ,ContDiffOn ℝ ∞ u (B.B.chart i).target→
    ∃ g:E₂→ℝ,ContDiff ℝ ∞ g ∧ EqOn g u O

/-- The retained rooms now cover every point of each full original
Gaussian angle, not merely the chosen chart centers. Once obtained,
local test identities can therefore be read on the entire old atlas. -/
theorem c30rTod5_every_point_on_every_true_charged_angular_chart_has_its_own_exact_retained_adjoint_room
    {H:ClassificationInput (M:=M) (S:=S)}{j:ℝ→ℝ×Y→M}(A:(i:Y)→OriginalNativeChargedHorizonRoom H j i)
    (B:C30RTod5ActualChargedMeasuredTrialBook A)
    (owns:∀i,originalNativeHorizonRoomReadsOnePhysicalPositiveScreen (A i))
    (i:Y)(z:E₂)(Z:z∈(B.B.chart i).target) :
    Nonempty (C30RTod5ActualChargedAdjointRoom A B i z) := by
  classical
  let e:=B.B.chart i
  let r:=A i
  let L:=chargedGaussianAngleInjection
  let K:=c30rTod5ReadSameProductAngle
  have mem:MapsTo (L∘K) e.target (originalChargedGaussianWrittenRoom r.δ r.O):=by
    intro x X
    have hit:K x∈Metric.ball (chartAt Ω i i) r.d:=(B.target i x).1 X
    have eq:actualSingleNullCollarRead (L (K x))=(0,0,K x):=by
      ext <;> simp [L,chargedGaussianAngleInjection,actualSingleNullCollarRead,axisRead,eAxis]
    rw [originalChargedGaussianWrittenRoom,Set.mem_preimage]
    change actualSingleNullCollarRead (L (K x))∈_
    rw [eq]
    have dp:=r.positive.1.trans_le r.width
    exact ⟨⟨neg_lt_zero.mpr dp,dp⟩,mem_univ _,r.ball (Metric.ball_subset_closedBall hit)⟩
  have ap(x:E₂)(X:x∈e.target):0<r.A.a (L (K x)):=
    ((owns i).2.2.2.2.2 _ (mem X)).1
  obtain ⟨as,bs,sym,pos⟩:=
    c30rTod5_the_original_screen_density_matrix_and_drift_coefficients_are_smooth_and_strictly_elliptic_in_their_actual_room
      r.A e.target mem ap
  obtain ⟨O,Zo,Ot,a,b,c,aa,bb,ar,br,sy,cp,c1,ell,u⟩:=
    c30rTod5_every_point_of_the_true_angular_operator_has_a_retained_uniformly_elliptic_ball_and_the_same_original_rows
      e.target e.open_target z Z (c30rTod5NativeAngularWeightedPrincipal r.A) (c30rTod5NativeAngularWeightedLower r.A)
      as bs (fun x _ k l=>sym k l x) pos
  exact ⟨⟨O,Zo,Ot,a,b,c,aa,bb,ar,br,sy,cp,c1,ell,u⟩⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_every_point_on_every_true_charged_angular_chart_has_its_own_exact_retained_adjoint_room