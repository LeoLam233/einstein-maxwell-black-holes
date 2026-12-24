import C30RSeatSpin.OriginalPhysicalEachActualFiniteEndHasOneLiteralFiniteCoverOfItsOwnSignedInwardAngularRoomsR3
import C30RSeatSpin.OriginalPhysicalTheSameWholeRegularCofinalCollarsAttachTheirOriginalOrbitAndReadTheExactSignedProductsR2

/-! Separate numerical depths, true logarithmic cofinal collars, and the
radius of the common signed chart. The selected angular spaces and rows
are the actual physical data of each already solved finite end. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Matrix Tod4 SpinEnd SpinClifford RestHarmonic Recovery ChartCovariance
open Tod3.SpinObstruction Tod3.SpinObstruction.C30RSeatSpin Tod3.SpinEnd.C30RSeatSpin
open EMClassification.C30RSeatEnds
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
variable {M S I:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)

structure C30RTod2ActualFinitePhysicalRoomTable
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(θ:ℝ)(w:Q→ℝ)
    (Y:I→Type*)[∀i,TopologicalSpace (Y i)]
    (ch:∀i,ChartedSpace Ω (Y i))(e:∀i,OpenPartialHomeomorph Q (ℝ×Y i)) where
  reg : ∀i,OpenPartialHomeomorph Q (ℝ×Y i)
  c : I→ℝ
  logCollar : ∀i,ActualTopologicalProductCollar Q (Y i)
  W : ∀i,ActualTopologicalProductCollar Q (Y i)
  cp : ∀i,0<c i
  regSource : ∀i,(reg i).source⊆(e i).source
  logSource : ∀i q,q∈(logCollar i).U↔q∈(e i).source∧(logCollar i).lower<(e i q).1
  Wreg : ∀i,((W i).U:Set Q)⊆(reg i).source
  Wlog : ∀i,((W i).U:Set Q)⊆(logCollar i).U
  Wregistered : ∀i (q:(W i).U),((W i).coordinates q).1=(reg i q.val).2 ∧
    Real.exp (-( (W i).coordinates q).2.val)=(reg i q.val).1
  Woriginal : ∀i,((W i).U:Set Q)⊆(e i).source
  disjointRooms : Pairwise (fun i j=>Disjoint ((W i).U:Set Q) ((W j).U:Set Q))
  cofinal : ∀i t,(W i).lower<t→∃s:ℝ,(logCollar i).lower<s ∧
    (actualSpinTrueOpenTailAbovePhysicalHeight (logCollar i) s:Set Q)⊆actualSpinTrueOpenTailAbovePhysicalHeight (W i) t
  writers : ∀i y,C30RTod2OneActualFiniteAngularInwardChamberWithItsSymmetricAmbient N Qe θ w (ch i) (reg i) (c i) y
  marks : ∀i,Finset (Y i)
  a : I→ℝ
  ap : ∀i,0<a i
  small : ∀i,2*a i<Real.exp (-(W i).lower)
  cut : ∀i y,y∈marks i→a i<(writers i y).radius
  covers : ∀i (y:Y i),∃j∈marks i,y∈(writers i j).k.source ∩ (writers i j).k ⁻¹' ((writers i j).angle:Set Ω)

set_option maxRecDepth 9500 in
theorem c30rTod2_the_actual_positive_finite_roster_installs_its_whole_physical_angular_cover_before_the_single_attachment
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(θ:ℝ)(w:Q→ℝ)
    (Y:I→Type*)[∀i,TopologicalSpace (Y i)][∀i,CompactSpace (Y i)][∀i,Nonempty (Y i)]
    (ch:∀i,ChartedSpace Ω (Y i))(e e₀:∀i,OpenPartialHomeomorph Q (ℝ×Y i))
    (p act:∀i,StationaryFlow (Y i))(speed κ l:I→ℝ)
    (sep:Pairwise (fun i j=>Disjoint (e i).source (e j).source))
    (positive:∀i,C30RTod2PositiveUncutSectionHasItsWholeOriginalRegularCollarAndItsSameLocalActualPhysicalWriters H N Qe
      (ch i) (e i) (e₀ i) (p i) (act i) (speed i) (κ i) (l i) w):
    Nonempty (C30RTod2ActualFinitePhysicalRoomTable N Qe θ w Y ch e):=by
  classical
  have take (i:I):C30RTod2TheActualFiniteAngularBookBeforeItsCommonAttachmentWithItsSymmetricAmbient N Qe θ w (ch i) (e i):=
    c30rTod2_each_actual_positive_collar_has_its_original_finite_inward_cover_and_the_same_symmetric_ambient_metric
      N Qe θ w (ch i) (e i) (e₀ i) (p i) (act i) (speed i) (κ i) (l i) (positive i)
  choose c reg T W all using take
  have rooms(i:I):((W i).U:Set Q)⊆(e i).source:=(all i).2.2.2.1.trans (all i).2.1
  have both(i:I):∀q:(W i).U,((W i).coordinates q).1=(reg i q.val).2 ∧
      Real.exp (-((W i).coordinates q).2.val)=(reg i q.val).1:=(all i).2.2.2.2.2.1
  have keep(i:I):∃ R:∀y:Y i,C30RTod2OneActualFiniteAngularInwardChamberWithItsSymmetricAmbient N Qe θ w (ch i) (reg i) (c i) y,
      ∃(J:Finset (Y i))(a:ℝ),0<a ∧ 2*a<Real.exp (-(W i).lower) ∧
        (∀y∈J,a<(R y).radius) ∧
        ∀y:Y i,∃j∈J,y∈(R j).k.source∩(R j).k ⁻¹' ((R j).angle:Set Ω):=(all i).2.2.2.2.2.2.2
  choose R J a radius using keep
  exact ⟨⟨reg,c,T,W,(fun i=>(all i).1),(fun i=>(all i).2.1),(fun i=>(all i).2.2.1),
    (fun i=>(all i).2.2.2.1),(fun i=>(all i).2.2.2.2.1),both,rooms,
    (fun i j h=>(sep h).mono (rooms i) (rooms j)),(fun i=>(all i).2.2.2.2.2.2.1),
    R,J,a,(fun i=>(radius i).1),(fun i=>(radius i).2.1),(fun i=>(radius i).2.2.1),(fun i=>(radius i).2.2.2)⟩⟩

end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod2_the_actual_positive_finite_roster_installs_its_whole_physical_angular_cover_before_the_single_attachment
