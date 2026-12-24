import TOD2_NORM_ACTUAL_NORMALIZED_PLANE_MAXWELL_GREEN_R11
import TOD2_NORM_ACTUAL_NULL_BRIDGE_SAME_PHYSICAL_PLANES_R3
import TOD2_NORM_ACTUAL_PLANE_SHIFT_READS_ITS_RADIAL_GAUGE_R2

/-! Fix the one original null-limiting frame, then take
an arbitrary sufficiently large height. The radial
gauge, original Maxwell primitive, and original twist
all use that exact selected graph in that one frame. -/
namespace EMClassification
open Set Filter Function Matrix Tod4 RadialLiftIVP
open scoped Manifold Topology ContDiff Matrix BigOperators ComplexConjugate
noncomputable section
set_option maxRecDepth 4930
set_option maxHeartbeats 4880000
local notation "E" => SpaceModel
local notation "V4" => SpaceTimeModel
local notation "X" => NormPlane
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace V4 M] [ChartedSpace E S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem ClassificationInput.norm_actual_null_one_fixed_frame_all_true_planes
    (H:ClassificationInput (M:=M) (S:=S)) (null:H.normActualContinuousNullFarPhase) :
    ∃(a δ:ℝ) (Q:E→L[ℝ]E),0<a ∧ 0<δ ∧ δ<1 ∧ δ≤H.selectedEnd.exponent ∧
      Function.Involutive Q ∧ (∀u:E,‖Q u‖=‖u‖) ∧
      let f := H.normActualNormalizedNullLapse a Q
      let b := H.normActualNormalizedNullShift a Q
      let h := H.normActualNormalizedSpatialMetric Q
      let q := normActualTransverseShiftRatio b
      let L := normNullPhaseNativeSpacetimeLinear a Q
      let J := fluxTransferMatrix L
      let G : Cov2 := fun z=>
        let y := (normOriginalTailFrame.symm z).2
        normOriginalStationaryMetricBlock (f y) (b y) (h y)
      let F : Cov2 := fun z=>Jᵀ*(show FourMatrix from H.normRealTailWrittenTensor H.F (L z))*J
      ∃R B C:ℝ,R≥max H.R 1 ∧ 0<B ∧ 0<C ∧
        (∀x:E,R<‖x‖→let W := fun n:ℝ=>C*‖x‖^(-n-δ:ℝ)
          0<f x ∧ NormWeightedCartesianJet f 0 x (W 0) (W 1) (W 2) ∧
          (∀i:Ix3,NormWeightedCartesianJet (fun y=>b y i) (if i=2 then 1 else 0) x (W 0) (W 1) (W 2)) ∧
          (∀i j:Ix3,NormWeightedCartesianJet (fun y=>h y i j) (if i=j then 1 else 0) x (W 0) (W 1) (W 2)) ∧
          1/2≤b x (2:Ix3) ∧
          ∀i:Fin 2,NormWeightedCartesianJet (fun y=>q y i) 0 x (W 0) (W 1) (W 2)) ∧
        ∀Z:ℝ,B≤Z→∃v:X→ℝ,∃φ:X→ℂ,
          let P := fun x=>normOriginalNullCollarChartC2 (ContinuousLinearMap.id ℝ E) Z v (0,x)
          let A := normActualPhysicalTiltOnPlane q Z v
          let W := sectionPullOne P (normNativeSourceTwist G 1)
          let E₀ := sectionPullOne P (fun y=>chartB F y (eAxis 0))
          let B₀ := sectionPullOne P (fun y=>chartB (writtenFixedHodge G F 1) y (eAxis 0))
          ContDiff ℝ 2 v ∧ (∀x,|v x|≤normTransverseRadius Z x/4) ∧
          (∀x,normDot x (A x)=0) ∧
          (∀x i,|fderiv ℝ v x (normTruePlanarEndpointAxis i)|≤
            (2*(C*((2:ℝ)^δ+2*2^(1+δ:ℝ)))/(1-δ))*(normTransverseRadius Z x)^(-δ:ℝ)) ∧
          ContDiff ℝ 2 φ ∧ Differentiable ℝ W ∧
          (∀x u,fderiv ℝ φ x u=(E₀ x u:ℂ)+Complex.I*(B₀ x u:ℂ)) ∧
          ∀x u v,sectionExteriorAt W x u v=4*(star (fderiv ℝ φ x u)*fderiv ℝ φ x v).im := by
  obtain ⟨p,δ,pn,_pnull,d0,d1,dH,Q,qinv,Qinner,R,r0,C,c0,jet⟩ := null
  let a := -p 0
  have a0 : 0<a := neg_pos.mpr pn
  have qN := norm_original_general_null_rotation_preserves_norm Q Qinner
  refine ⟨a,δ,Q,a0,d0,d1,dH,qinv,qN,?_⟩
  let q := normActualTransverseShiftRatio (H.normActualNormalizedNullShift a Q)
  have qR (x:E) (hx:R<‖x‖) (i:Fin 2) :
      NormWeightedCartesianJet (fun y=>q y i) 0 x
        (C*‖x‖^(-δ:ℝ)) (C*‖x‖^(-1-δ:ℝ)) (C*‖x‖^(-2-δ:ℝ)) := by
    simpa only [neg_zero,zero_sub] using (jet x hx).2.2.2.2.2 i
  obtain ⟨B,b0,choose⟩ := norm_actual_original_transverse_planes_and_slope_at_every_large_height q R C δ c0.le d0 d1 qR
  obtain ⟨R₂,_r₂,resolve⟩ := H.norm_actual_normalized_true_plane_Maxwell_twist_and_C2 a a0 Q qinv qN
  let K := max B (2*R₂+1)
  refine ⟨R,K,C,r0,b0.trans_le (le_max_left _ _),c0,jet,fun Z hz=>?_⟩
  have Z0 : 0<Z := b0.trans_le ((le_max_left _ _).trans hz)
  have far : R₂<Z/2 := by have w := (le_max_right B (2*R₂+1)).trans hz;linarith only [w]
  obtain ⟨v,v2,amp,dil,sl⟩ := choose Z ((le_max_left _ _).trans hz)
  obtain ⟨φ,φ2,D,P,W⟩ := resolve Z Z0 far v v2 amp
  refine ⟨v,φ,v2,amp,fun x=>norm_actual_real_radial_graph_gauge_read q Z v x (dil x),sl,φ2,D,P,W⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.norm_actual_null_one_fixed_frame_all_true_planes
