import C30RTod5TheActualMixedStationaryChartAndItsSignedTravelCoframeReadTheVerySameFourOriginalRindlerColumnsR5
import C30RTod5TheActualZeroDiagonalFlightOfAMixedPhysicalEndForcesItsOriginalTwoNormalAndMovingAngularTransportAtEveryRealTime

namespace EMClassification.Tod4
open Set Filter Function Topology
open C30RSeatEnds Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E M] [TopologicalSpace S][ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}

private theorem c30rTod5_four_native_travel_slots_unpack_every_actual_double_normal_and_angle_parameter
    (a b:ℝ)(z:Ω):
    let p:=c30rTod5CanonicalTravelSlots.symm (a,b,z)
    p 0=a ∧ p 1=b ∧ (p 2,p 3)=z :=by
  intro p
  exact ⟨rfl,rfl,rfl⟩

/-- On the original positive mixed end the normal chart is not merely a
formal expansion at a completed corner. The genuine global product
and the local signed Rindler chart agree on a whole positive germ,
including their exact common angular motion. -/
theorem c30rTod5_the_signed_original_stationary_product_is_the_same_physical_rindler_writer_on_its_whole_positive_germ
    {C K:Type*}[TopologicalSpace C][TopologicalSpace K]
    (N:RestActualOriginalPhysicalEndReceipt H τ)
    (e:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×C))
    (l:ℝ)(mark:C≃ₜK)
    (G:Ω×K→M)(κ η:ℝ)(P:StationaryFlow C)
    (flight:∀r∈Ioo (0:ℝ) η,∀t y,(r*Real.exp (κ*t),r*Real.exp (-(κ*t)))∈truePositiveNormalSquare η→
      H.flow.eval t (G ((r,r),mark y))=
        G ((r*Real.exp (κ*t),r*Real.exp (-(κ*t))),mark (P.eval t y)))
    (event:∀s>l,∀y:C,(N.product (0,e.symm (s,y))).val=G ((Real.exp (-s),Real.exp (-s)),mark y))
    (c:K)(A:OriginalCountedPhysicalRindlerPatch H G κ c)
    (L:(ℝ×Ω)≃L[ℝ]SpaceModel)(rad:ℝ→ℝ)
    (q:SpaceModel→OrbitSpace H.flow H.outside)(x:E) :
    let R:=c30rTod5AbsoluteStationarySignedTravelSlots L
    let angle(t:ℝ×Ω):Ω:=
      A.θ (mark (P.eval t.1 (mark.symm (A.θ.symm t.2))))
    let F:=c30rTod5LiteralSignedMixedRindlerTransition L κ rad angle
    let V(z:E):M:=(N.product ((R z).1,q (actualAxisRepack z).2)).val
    (∀ᶠ z:E in 𝓝 x,
      let s:=R z
      let r:=rad s.2.1
      let y:=mark.symm (A.θ.symm s.2.2)
      r∈Ioo (0:ℝ) η ∧ l< -Real.log r ∧
      q (actualAxisRepack z).2=e.symm (-Real.log r,y) ∧
      mark (P.eval s.1 y)∈A.θ.source ∧
      (r*Real.exp (κ*s.1),r*Real.exp (-(κ*s.1)))∈truePositiveNormalSquare η ∧ F z∈A.O) →
    V=ᶠ[𝓝 x] (A.X∘F) :=by
  intro R angle F V win
  filter_upwards [win] with z W
  let s:=R z
  let r:=rad s.2.1
  let y:=mark.symm (A.θ.symm s.2.2)
  let m:=mark (P.eval s.1 y)
  let a:=r*Real.exp (κ*s.1)
  let b:=r*Real.exp (-(κ*s.1))
  obtain ⟨rp,deep,read,near,inN,inside⟩:=W
  have a0:0<a:=mul_pos rp.1 (Real.exp_pos _)
  have b0:0<b:=mul_pos rp.1 (Real.exp_pos _)
  have coords:(F z) 0=a ∧ (F z) 1=b ∧ ((F z) 2,(F z) 3)=A.θ m:=
    c30rTod5_four_native_travel_slots_unpack_every_actual_double_normal_and_angle_parameter a b (A.θ m)
  obtain ⟨_,_,flew,_,_⟩:=A.positive_room (F z) inside (coords.1.symm ▸ a0) (coords.2.1.symm ▸ b0)
  have ft : G ((a,b),m)=A.X (F z):=by
    rw [coords.1,coords.2.1,coords.2.2,A.θ.left_inv near] at flew
    exact flew.symm
  have at0:(N.product (0,q (actualAxisRepack z).2)).val=G ((r,r),mark y):=by
    rw [read,event (-Real.log r) deep y,neg_neg,Real.exp_log rp.1]
  change (N.product (s.1,q (actualAxisRepack z).2)).val=A.X (F z)
  rw [N.flow,at0]
  exact (flight r rp s.1 y inN).trans ft
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_signed_original_stationary_product_is_the_same_physical_rindler_writer_on_its_whole_positive_germ
