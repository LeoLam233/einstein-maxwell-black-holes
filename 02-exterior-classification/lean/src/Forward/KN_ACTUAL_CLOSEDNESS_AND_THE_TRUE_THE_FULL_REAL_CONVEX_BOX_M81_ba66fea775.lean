import integration_tod3.StationaryActualRealChartPrimitive
import TOD2_FORWARD_KN_ACTUAL_THE_TWO_REAL_SOURCE_GRADIENTS_OF_THE_SAME_REDUCED_SECOND_ER_NST_POTENTIAL_ARE_THE_TIME_ROWS_OF_THE_TRUE_FIELD_AND_ITS_ORIENTED_HODGE_M42
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci ChartCovariance PairedGeometry StationaryRotation StationaryPrimitive StationaryTransform
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
local notation "E" => SpaceTimeModel

theorem kn_actual_zero_time_derivative_of_one_true_complex_component_gives_full_translation_invariance_on_the_original_convex_room
    (U : Set SpaceTimeModel) (hU : Convex ℝ U) (f : SpaceTimeModel→ℂ)
    (hd : ∀ x∈U,DifferentiableAt ℝ f x)
    (hT : ∀ x∈U,(fderiv ℝ f x) (eAxis 0)=0) :
    translationInvariantOn (eAxis 0) f U := by
  intro r x hx hy
  let v := r • eAxis 0
  let l := fun t : ℝ=>x+t • v
  have hline (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : l t∈U := by
    have e : l t=thetaRay x (x+r • eAxis 0) t := by
      unfold l v thetaRay
      rw [add_sub_cancel_left]
    rw [e]
    exact thetaRay_convex U hU x _ hx hy t ht
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  have eqL : (L : ℝ→SpaceTimeModel)=(fun t=>t • v) := by funext t; simp [L]
  have hl (t : ℝ) : HasDerivAt l v t := by
    have A := (show HasFDerivAt L L t from L.hasFDerivAt).hasDerivAt
    have B : HasDerivAt (fun t : ℝ=>t • v) v t := by
      simpa only [eqL,show L 1=v by simp [L]] using A
    exact B.const_add x
  have hz (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      HasDerivWithinAt (f ∘ l) 0 (Icc (0:ℝ) 1) t := by
    have K := (hd (l t) (hline t ht)).hasFDerivAt.comp_hasDerivAt t (hl t)
    have e : (fderiv ℝ f (l t)) v=0 := by simp [v,hT _ (hline t ht)]
    rw [e] at K
    exact K.hasDerivWithinAt
  have res := norm_image_sub_le_of_norm_deriv_le_segment_01' (C:=0) hz (fun _ _=>by simp)
  have eq : (f ∘ l) 1=(f ∘ l) 0 := sub_eq_zero.mp (norm_le_zero_iff.mp res)
  simpa [l,v] using eq

theorem kn_actual_the_original_closed_complex_Maxwell_form_and_its_genuine_electric_potential_are_stationary_on_the_entire_same_physical_chart_by_Cartans_formula
    (Ω:Set E) (g:Cov2) (Er Φ:E→ℂ) (F H:E→Two) (P:ActualOriginalRotationChart Ω g Er Φ F H):
    translationInvariantOn (eAxis 0) Φ Ω ∧ ∀i j,translationInvariantOn (eAxis 0) (fun z=>F z i j) Ω:=by
  have op:=P.ernst.isOpen
  have conv:=P.ernst.convex
  have pd (y:E) (hy:y∈Ω):ContDiffAt ℝ ∞ Φ y:=P.phiSmooth.contDiffAt (op.mem_nhds hy)
  have fd(i j:Ix4) (y:E) (hy:y∈Ω):DifferentiableAt ℝ (fun z=>F z i j) y:=
    ((P.FSmooth i j).contDiffAt (op.mem_nhds hy)).differentiableAt (by simp)
  have slot(y:E) (hy:y∈Ω) (i:Ix4):F y 0 i=chartPotentialOne Φ y i:=by
    have e:=congrFun (P.Fcontract y hy) i
    change iTwo (realToComplexSlot stationTime) (F y) i=chartPotentialOne Φ y i at e
    simpa only [show iTwo (realToComplexSlot stationTime) (F y) i=F y 0 i by simp [iTwo,realToComplexSlot,stationTime,Fin.sum_univ_succ]] using e
  refine ⟨kn_actual_zero_time_derivative_of_one_true_complex_component_gives_full_translation_invariance_on_the_original_convex_room Ω conv Φ (fun y hy=>(pd y hy).differentiableAt (by simp)) ?_,?_⟩
  · intro y hy
    change chartPotentialOne Φ y 0=0
    rw [←slot y hy]
    linear_combination (1/2:ℂ)*(P.Fskew y hy 0 0)
  · intro i j
    apply kn_actual_zero_time_derivative_of_one_true_complex_component_gives_full_translation_invariance_on_the_original_convex_room Ω conv _ (fd i j)
    intro y hy
    have germ(i:Ix4):(fun z=>F z 0 i)=ᶠ[𝓝 y](fun z=>chartPotentialOne Φ z i):=(op.eventually_mem hy).mono (fun z hz=>slot z hz i)
    have dr(i j:Ix4):dSlot (fun z=>F z 0 i) y j=dSlot (fun z=>chartPotentialOne Φ z i) y j:=
      congrArg (fun L:E→L[ℝ]ℂ=>L (eAxis j)) (germ i).fderiv_eq
    have ag:(fun z=>F z j 0)=ᶠ[𝓝 y](fun z=> -(F z 0 j)):=(op.eventually_mem hy).mono (fun z hz=>P.Fskew z hz j 0)
    have flip:dSlot (fun z=>F z j 0) y i= -dSlot (fun z=>F z 0 j) y i:=by
      unfold dSlot
      rw [ag.fderiv_eq]
      exact congrArg (fun L:E→L[ℝ]ℂ=>L (eAxis i)) (show fderiv ℝ (fun z=> -(F z 0 j)) y= -(fderiv ℝ (fun z=>F z 0 j) y) from (fd 0 j y hy).hasFDerivAt.neg.fderiv)
    have clo:=congrFun (congrFun (congrFun (P.Fclosed y hy) 0) i) j
    change dSlot (fun z=>F z i j) y 0+dSlot (fun z=>F z j 0) y i+dSlot (fun z=>F z 0 i) y j=0 at clo
    have curl:=congrFun (congrFun (dChart_actual_potential_closed Φ y ((pd y hy).of_le (by simp))) i) j
    change dSlot (fun z=>chartPotentialOne Φ z j) y i-dSlot (fun z=>chartPotentialOne Φ z i) y j=0 at curl
    rw [flip,dr j i,dr i j] at clo
    change dSlot (fun z=>F z i j) y 0=0
    linear_combination clo+curl

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_zero_time_derivative_of_one_true_complex_component_gives_full_translation_invariance_on_the_original_convex_room
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_closed_complex_Maxwell_form_and_its_genuine_electric_potential_are_stationary_on_the_entire_same_physical_chart_by_Cartans_formula
