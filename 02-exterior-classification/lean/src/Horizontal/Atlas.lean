import C30RSeatHorizontalTriple

namespace EMClassification.Tod3.ChartCovariance
open Set Filter Function StationaryRicci StationaryTransform StationaryPrimitive Tod4
open scoped Topology ContDiff Manifold BigOperators Matrix
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- A conclusion, not an additional hypothesis on H. The same fixed
choice of originals spans every DOC point and every parameter.
The global two-form is not asserted to have a global primitive. -/
structure C30RPhysicalStationaryAtlas (H : ClassificationInput (M:=M) (S:=S))
    (Q : ActualNormalizedErnstPotentials H) (W : (p:H.outside)→ActualAffinePhysicalBox H p) : Prop where
  covers : ∀ p,∃ x∈(W p).dom,(W p).read x=p
  orientations : ∀ p,(W p).c30rPositive Q
  wholeCurvature : ∀ s p,HasMFDerivAt STModel RModel (actualPhysicalD H Q.a Q.b Q.ψ s) (p:H.outside).val
    (actualPhysicalTheta H Q.o Q.a Q.b Q.ψ s p.val (H.T p.val))
  closed : ∀ s p z,z∈(extChartAt STModel p).target →(extChartAt STModel p).symm z∈H.outside → ∀ i j k:Ix4,
    exteriorDerivative (coordTensor (actualPhysicalTheta H Q.o Q.a Q.b Q.ψ s) p) z i j k=0
  sameForm : ∀ p s x,x∈(W p).dom→∀ i j,
    (W p).pullOriginal (actualPhysicalTheta H Q.o Q.a Q.b Q.ψ s) x i j=
      (registeredPrimitiveTheta ((W p).c30rU Q) ((W p).originalCorrected Q.a Q.b) s x i j).re
  families : ∀ p,Nonempty (ActualBoxActionFamily (W p) Q.a Q.b Q.ψ)
  hasPrimitive : ∀ p s,∃ w,(W p).c30rPrimitive Q s w
  active : ∀ p s,0≤s→s≤1→∀ w,(W p).c30rPrimitive Q s w→
    let V := W p
    let t := Real.arccos s
    Real.cos t=s ∧ Real.sin t=Real.sqrt (1-s^2) ∧
    (∀ i j,translationInvariantOn (eAxis 0) (fun y=>V.c30rMetric Q w t y i j) V.dom) ∧
    (∀ i j,translationInvariantOn (eAxis 0) (fun y=>V.c30rFirst Q w t y i j) V.dom) ∧
    (∀ i j,translationInvariantOn (eAxis 0) (fun y=>V.c30rSecond Q w t y i j) V.dom) ∧
    ∀ x∈V.dom,actualPhysicalChi H Q.a Q.b Q.ψ s (V.read x).val≠0 →
      (∃ J:R4,IsUnit J.det ∧ V.c30rMetric Q w t x=J.transpose*ηLorentzFour*J) ∧
      ActualRotationAt V.metric (V.originalErnst Q.a Q.b Q.ψ) (V.originalPhi Q.a Q.b)
        V.originalMaxwell (V.originalCorrected Q.a Q.b) (fun _=>w) t x
  pairs : ∀ p q s,0≤s→s≤1→∀ w v,(W p).c30rPrimitive Q s w→(W q).c30rPrimitive Q s v→
    ∀ x∈(W p).dom,∀ y∈(W q).dom,(W p).read x=(W q).read y→c30rPhysicalOverlap (W p) (W q) Q s w v x y
  triples : ∀ p q r s,∀ w v h,(W p).c30rPrimitive Q s w→(W q).c30rPrimitive Q s v→(W r).c30rPrimitive Q s h→
    ∀ x∈(W p).dom,∀ y∈(W q).dom,∀ z∈(W r).dom,(W p).read x=(W q).read y→(W p).read x=(W r).read z→
      c30rPhysicalTriple (W p) (W q) (W r) w v h x y z

theorem c30rAllRegularStationaryAtlas (H : ClassificationInput (M:=M) (S:=S)) :
    ∃ (Q : ActualNormalizedErnstPotentials H) (W : (p:H.outside)→ActualAffinePhysicalBox H p),
      C30RPhysicalStationaryAtlas H Q W := by
  classical
  obtain ⟨Q⟩ := actual_normalized_Ernst_potentials_from_original_input H
  choose W ori charts fam using Q.local_physical_action
  refine ⟨Q,W,⟨?_,ori,Q.physicalTheta_contracts_to_dD,Q.physicalTheta_closed_in_original_charts,
    fun p s x hx=>(W p).physicalTheta_reads_registered Q.o (ori p) Q.a Q.b Q.ψ s x hx,
    fam,fun p s=>(W p).c30rPrimitive_exists Q (fam p).some s,?_,?_,?_⟩⟩
  · intro p
    exact ⟨actualAxisRepack.symm (0,(W p).q),(actual_affineTimeCell_geometry _ _ (W p).radius_pos).2.2.1,(W p).center⟩
  · intro p s s0 s1 w good V t
    have wn (x : SpaceTimeModel) (hx : x∈V.dom) : w x 0=1-(registeredAngleDenPoly (V.c30rU Q)).eval x s := by
      rw [actual_registered_den_poly_eval,V.c30rPhysicalChi_read Q s x hx]; exact good.2.1 x hx
    obtain ⟨ct,st,gs,fs,hs,eq⟩ := actual_classification_c30r_local_action V.dom V.metric
      (V.originalErnst Q.a Q.b Q.ψ) (V.originalPhi Q.a Q.b) V.originalMaxwell (V.originalCorrected Q.a Q.b)
      (charts p) (V.originalPhi_stationary Q.a Q.b Q.aFlow Q.bFlow) V.originalMaxwell_stationary
      s s0 s1 w good.1 wn good.2.2
    exact ⟨ct,st,gs,fs,hs,fun x hx reg=>eq x hx (fun e=>reg ((V.c30rPhysicalChi_read Q s x hx).symm.trans e))⟩
  · intro p q s s0 s1 w v cw cv x hx y hy same
    exact c30rProvePhysicalOverlap (W p) (W q) Q (ori p) (ori q) (charts p) s s0 s1 w v cw cv x y hx hy same
  · intro p q r s w v h cw cv ch x hx y hy z hz eqv eqh
    exact c30rProvePhysicalTriple (W p) (W q) (W r) Q (ori p) (ori q) (ori r) s w v h cw cv ch x y z hx hy hz eqv eqh

#print axioms c30rAllRegularStationaryAtlas
end
end EMClassification.Tod3.ChartCovariance
