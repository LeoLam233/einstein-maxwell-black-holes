import TOD2_NORM_ACTUAL_ARBITRARY_HEIGHT_PLANE_WITH_SLOPE
import TOD2_NORM_ACTUAL_WHOLE_PLANE_GREEN_SOURCE_R2

/-! Connect the genuinely chosen transverse graph of the
original b to one original F and one original twist on the
entire plane, for every sufficiently large height. -/
namespace EMClassification
open Set Filter Function Matrix Tod4 RadialLiftIVP
open scoped Manifold Topology ContDiff BigOperators ComplexConjugate
noncomputable section
set_option maxRecDepth 4560
set_option maxHeartbeats 3100000
local notation "E" => SpaceModel
local notation "V4" => SpaceTimeModel

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace E S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_actual_null_supplies_all_large_same_physical_planes_with_slope
    (H : ClassificationInput (M:=M) (S:=S)) (phase : H.normActualContinuousNullFarPhase) :
    ∃(p:Ix4→ℝ) (δ:ℝ) (Q:E→L[ℝ]E),p 0<0 ∧ 0<δ ∧ δ<1 ∧
       (∀u:E,‖Q u‖=‖u‖) ∧
       ∃B>0,∃L>0,∀Z:ℝ,B≤Z→∃v:NormPlane→ℝ,∃φ:NormPlane→ℂ,
            let q := normActualTransverseShiftRatio (H.normActualNormalizedNullShift (-p 0) Q)
            let P := fun x=>normOriginalNullCollarChartC2 Q Z v (0,x)
            let W := normSameSectionTwist (sectionPullOne P H.normRealTailTwist)
            ContDiff ℝ 2 v ∧
            (∀x,|v x|≤normTransverseRadius Z x/4) ∧
            (∀x,let a := normActualRadialGraphOffset (normPhysicalQInPlanarCoordinates q) Z v x
              x.1*a.1+x.2*a.2=0) ∧
            (∀x j,|fderiv ℝ v x (normTruePlanarEndpointAxis j)|≤L*(normTransverseRadius Z x)^(-δ:ℝ)) ∧
            Differentiable ℝ φ ∧
            (∀x u,fderiv ℝ φ x u=
               (H.normRealTailElectricContraction (P x) (fderiv ℝ P x u):ℂ)+
               Complex.I*(H.normRealTailMagneticContraction (P x) (fderiv ℝ P x u):ℂ)) ∧
            ∀x,normDiv (fun y=>((W y).2,-(W y).1)) x=
              4*((starRingEnd ℂ) (normTransversePhi₁ φ x)*normTransversePhi₂ φ x).im := by
  obtain ⟨p,δ,pn,_null,d0,d1,_dH,Q,_inv,Qorth,R,_,C,c0,P⟩ := phase
  let q := normActualTransverseShiftRatio (H.normActualNormalizedNullShift (-p 0) Q)
  have read (x:E) (hx:R<‖x‖) (i:Fin 2) :
      NormWeightedCartesianJet (fun w=>q w i) 0 x
        (C*‖x‖^(-δ:ℝ)) (C*‖x‖^(-1-δ:ℝ)) (C*‖x‖^(-2-δ:ℝ)) := by
    simpa only [neg_zero,zero_sub] using (P x hx).2.2.2.2.2 i
  have Qi : ∀x:E,‖Q x‖=‖x‖ := norm_original_general_null_rotation_preserves_norm Q Qorth
  obtain ⟨B,b0,V⟩ := norm_actual_original_transverse_planes_and_slope_at_every_large_height q R C δ c0.le d0 d1 read
  obtain ⟨R',_,G⟩ := H.norm_actual_entire_plane_green_from_same_Maxwell
  let K := max B (2*R'+1)
  let L₀ := (2*(C*((2:ℝ)^δ+2*2^(1+δ:ℝ)))/(1-δ))
  have L0 : 0<L₀ := by unfold L₀;positivity
  refine ⟨p,δ,Q,pn,d0,d1,Qi,K,b0.trans_le (le_max_left _ _),L₀,L0,?_⟩
  intro Z hz
  have z0 : 0<Z := (b0.trans_le (le_max_left B (2*R'+1))).trans_le hz
  have zR : R'<Z/2 := by
    have e := (le_max_right B (2*R'+1)).trans hz
    linarith only [e]
  obtain ⟨v,vr,vA,vA0,vD⟩ := V Z ((le_max_left B (2*R'+1)).trans hz)
  obtain ⟨φ,φr,φread,φsrc⟩ := G Q Qi Z z0 zR v vr vA
  exact ⟨v,φ,vr,vA,vA0,vD,φr,φread,φsrc⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_actual_null_supplies_all_large_same_physical_planes_with_slope
