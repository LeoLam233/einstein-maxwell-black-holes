import TOD4_GRAPH_ACTUAL_VERTICAL_APPENDIX_FULL_JET_R4
import TOD4_GRAPH_ACTUAL_FACE_METRIC_VOLUME_INVARIANT_R4

import TOD4_GRAPH_ACTUAL_FILLING_STATIONARY_CONORMAL_FLUX_R3

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

private theorem c30rTod5_actual_reflected_graph_slope_all_slots (J:ActualGraphFullJet)(i:Ix3):
    (actualGraphFaceJetReflect J).2.2 i=(-actualGraphFaceSign i)*J.2.2 i:=by
  change -actualGraphFaceReflect J.2.2 i=_
  rw [actualGraphFaceReflect_slot,neg_mul]

private theorem c30rTod5_actual_reflected_graph_conormal_all_slots (J:ActualGraphFullJet)(i:Ix4):
    actualFillingTimeGraphConormal (fun j=>(actualGraphFaceJetReflect J).2.2 j) i=
      (-actualGraphFaceMetricSign i)*actualFillingTimeGraphConormal (fun j=>J.2.2 j) i:=by
  refine Fin.cases ?_ (fun j=>?_) i
  · norm_num [actualFillingTimeGraphConormal,actualGraphFaceMetricSign]
  · change -(actualGraphFaceJetReflect J).2.2 j=(-actualGraphFaceSign j)*(-J.2.2 j)
    rw [c30rTod5_actual_reflected_graph_slope_all_slots]
    ring

/-- The true physical normalized normal reverses, while its
metric volume stays the same. This is the full four-flux
used by the nonstationary local maximal graph, not a new
Euler flux introduced at the seam. -/
theorem c30rTod5_the_actual_vertical_graph_four_flux_and_pressure_obey_the_original_opposite_normal_metric_symmetry
    (G:Cov2)(J:ActualGraphFullJet)
    (H:actualGraphFaceMetricPull G (actualGraphFaceJetSpacetime (actualGraphFaceJetReflect J))=
        G (actualGraphFaceJetSpacetime (actualGraphFaceJetReflect J)))
    (D:IsUnit (G (actualGraphFaceJetSpacetime J)).det):
    actualGraphFaceJetPressure G (actualGraphFaceJetReflect J)=actualGraphFaceJetPressure G J ∧
    ∀i:Ix4,actualGraphVerticalFrozenJetFlux G i (actualGraphFaceJetReflect J)=
      (-actualGraphFaceMetricSign i)*actualGraphVerticalFrozenJetFlux G i J:=by
  let y:=actualGraphFaceJetSpacetime J
  let z:=actualGraphFaceJetSpacetime (actualGraphFaceJetReflect J)
  let S:=actualGraphFaceMetricDiagonal
  have yz:actualGraphSpacetimeFaceReflect z=y:=by
    rw [show z=actualGraphSpacetimeFaceReflect y from actualGraphFaceJetSpacetime_reflect J]
    exact actualGraphSpacetimeFaceReflect_involutive y
  have h:G z=S*G y*S:=by
    rw [←H]
    ext i j
    rw [actualGraphFaceMetricDiagonal_conjugate_slot]
    unfold actualGraphFaceMetricPull
    rw [yz]
  have inv(i j:Ix4):((G z)⁻¹) i j=actualGraphFaceMetricSign i*actualGraphFaceMetricSign j*((G y)⁻¹) i j:=by
    rw [h,actualGraphFaceMetricDiagonal_conjugate_inverse _ D,actualGraphFaceMetricDiagonal_conjugate_slot]
  have p:=actualGraphFaceJetPressure_is_signed_invariant G J inv
  have volume:chartVolumeDensity G z=chartVolumeDensity G y:=by
    unfold chartVolumeDensity
    rw [h,actualGraphFaceMetricDiagonal_conjugate_det]
  let a:=actualFillingTimeGraphConormal (fun j=>J.2.2 j)
  let b:=actualFillingTimeGraphConormal (fun j=>(actualGraphFaceJetReflect J).2.2 j)
  have v(i:Ix4):((G z)⁻¹).mulVec b i=
      (-actualGraphFaceMetricSign i)*((G y)⁻¹).mulVec a i:=by
    rw [Matrix.mulVec,dotProduct,Matrix.mulVec,dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [inv,show b j=(-actualGraphFaceMetricSign j)*a j from c30rTod5_actual_reflected_graph_conormal_all_slots J j]
    calc
      _=(actualGraphFaceMetricSign j*actualGraphFaceMetricSign j)*
          ((-actualGraphFaceMetricSign i)*(((G y)⁻¹) i j*a j)):=by ring
      _=_:=by rw [actualGraphFaceMetricSign_sq,one_mul]
  have norm(i:Ix4):
      stationaryGraphNormalCoord G (fun _ j=>(actualGraphFaceJetReflect J).2.2 j) z i =
        (-actualGraphFaceMetricSign i)*stationaryGraphNormalCoord G (fun _ j=>J.2.2 j) y i:=by
    rw [actualFilling_true_normal_same_full_conormal_raised,actualFilling_true_normal_same_full_conormal_raised]
    change -(((G z)⁻¹).mulVec b i)/Real.sqrt (actualGraphFaceJetPressure G (actualGraphFaceJetReflect J))=
      (-actualGraphFaceMetricSign i)*(-(((G y)⁻¹).mulVec a i)/Real.sqrt (actualGraphFaceJetPressure G J))
    rw [p,v]
    ring
  refine ⟨p,fun i=>?_⟩
  unfold actualGraphVerticalFrozenJetFlux actualGraphVerticalPhysicalFlux
  rw [show actualAxisRepack.symm ((actualGraphFaceJetReflect J).2.1,(actualGraphFaceJetReflect J).1)=z from rfl,
    show actualAxisRepack.symm (J.2.1,J.1)=y from rfl,volume,norm]
  ring

/-- Differentiate the true four-flux symmetry in the real
height coordinate on its own open Lorentz germ. The source
in the original nonstationary weak equation is odd; it is
not erased before using the finite-face weak reflection. -/
theorem c30rTod5_the_true_nonstationary_graph_flux_and_lower_source_have_both_parities_on_the_same_open_reflected_metric_germ
    (G:Cov2)(J:ActualGraphFullJet)
    (near:∀ᶠ K in 𝓝 J,IsUnit (G (actualGraphFaceJetSpacetime K)).det ∧
      actualGraphFaceMetricPull G (actualGraphFaceJetSpacetime (actualGraphFaceJetReflect K))=
        G (actualGraphFaceJetSpacetime (actualGraphFaceJetReflect K)))
    (d:∀i:Ix4,DifferentiableAt ℝ (actualGraphVerticalFrozenJetFlux G i) J ∧
      DifferentiableAt ℝ (actualGraphVerticalFrozenJetFlux G i) (actualGraphFaceJetReflect J)):
    (∀i:Ix3,actualGraphVerticalFrozenJetFlux G i.succ (actualGraphFaceJetReflect J)=
      -(actualGraphFaceSign i)*actualGraphVerticalFrozenJetFlux G i.succ J) ∧
    actualGraphVerticalOriginalLowerSource G (actualGraphFaceJetReflect J)=
      -actualGraphVerticalOriginalLowerSource G J:=by
  let R:=actualGraphFaceJetReflect J
  let t:=J.2.1
  let L:=fun s:ℝ=>(J.1,s,J.2.2)
  have LC:Continuous L:=continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have L0:L t=J:=by cases J; rfl
  let LR:=fun s:ℝ=>(R.1,s,R.2.2)
  have LRC:ContDiff ℝ ∞ LR:=contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  have LR0:LR (-t)=R:=by
    change (R.1,R.2.1,R.2.2)=R
    exact Prod.eta _
  have LS:ContDiff ℝ ∞ L:=contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  have same:∀ᶠ s in 𝓝 t,IsUnit (G (actualGraphFaceJetSpacetime (L s))).det ∧
      actualGraphFaceMetricPull G (actualGraphFaceJetSpacetime (actualGraphFaceJetReflect (L s)))=
        G (actualGraphFaceJetSpacetime (actualGraphFaceJetReflect (L s))) :=by
    have B : Tendsto L (𝓝 t) (𝓝 (L t)) := LC.continuousAt
    rw [L0] at B
    exact B.eventually near
  let U(i:Ix4):ℝ→ℝ:=actualGraphVerticalFrozenJetFlux G i ∘ L
  let V(i:Ix4):ℝ→ℝ:=actualGraphVerticalFrozenJetFlux G i ∘ LR
  have UV(i:Ix4):(fun s:ℝ=>V i (-s))=ᶠ[𝓝 t] (fun s:ℝ=>-actualGraphFaceMetricSign i*U i s):=by
    filter_upwards [same] with s hs
    exact (c30rTod5_the_actual_vertical_graph_four_flux_and_pressure_obey_the_original_opposite_normal_metric_symmetry
      G (L s) hs.2 hs.1).2 i
  have first(i:Ix4):DifferentiableAt ℝ (U i) t:=
    (show DifferentiableAt ℝ (actualGraphVerticalFrozenJetFlux G i) (L t) from L0.symm ▸ (d i).1).comp t
      (LS.differentiable (by simp) t)
  have second(i:Ix4):DifferentiableAt ℝ (V i) (-t):=
    (show DifferentiableAt ℝ (actualGraphVerticalFrozenJetFlux G i) (LR (-t)) from LR0.symm ▸ (d i).2).comp (-t)
      (LRC.differentiable (by simp) (-t))
  have rate(i:Ix4):actualGraphVerticalFrozenJetTimeSource G i R=
      actualGraphFaceMetricSign i*actualGraphVerticalFrozenJetTimeSource G i J:=by
    have swap:HasDerivAt (fun s:ℝ=>-s) (-1) t:=(hasDerivAt_id t).neg
    have Vd:=((second i).hasDerivAt.comp t swap).congr_of_eventuallyEq (UV i).symm
    have Ud:HasDerivAt (fun s:ℝ=>-actualGraphFaceMetricSign i*U i s)
        (-actualGraphFaceMetricSign i*deriv (U i) t) t:=(first i).hasDerivAt.const_mul _
    have a:=Vd.unique Ud
    change deriv (V i) (-t) * (-1)= -actualGraphFaceMetricSign i*deriv (U i) t at a
    change deriv (V i) (-t)=actualGraphFaceMetricSign i*deriv (U i) t
    linarith only [a]
  refine ⟨fun i=>?_,?_⟩
  · exact (c30rTod5_the_actual_vertical_graph_four_flux_and_pressure_obey_the_original_opposite_normal_metric_symmetry
      G J near.self_of_nhds.2 near.self_of_nhds.1).2 i.succ
  · change actualGraphVerticalOriginalLowerSource G R=_
    unfold actualGraphVerticalOriginalLowerSource
    rw [rate 0]
    have sum:(∑ i:Ix3,actualGraphVerticalFrozenJetTimeSource G i.succ R*R.2.2 i)=
        -(∑ i:Ix3,actualGraphVerticalFrozenJetTimeSource G i.succ J*J.2.2 i):=by
      rw [←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [rate i.succ,show R.2.2 i=(-actualGraphFaceSign i)*J.2.2 i from
        c30rTod5_actual_reflected_graph_slope_all_slots J i]
      change actualGraphFaceSign i * actualGraphVerticalFrozenJetTimeSource G i.succ J *
        (-actualGraphFaceSign i*J.2.2 i)=_
      calc
        _=(actualGraphFaceSign i*actualGraphFaceSign i)*
            (-(actualGraphVerticalFrozenJetTimeSource G i.succ J*J.2.2 i)):=by ring
        _=_:=by rw [actualGraphFaceReflect_sq,one_mul]
    rw [sum,show actualGraphFaceMetricSign 0= -1 from rfl]
    ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_vertical_graph_four_flux_and_pressure_obey_the_original_opposite_normal_metric_symmetry
#print axioms EMClassification.Tod4.c30rTod5_the_true_nonstationary_graph_flux_and_lower_source_have_both_parities_on_the_same_open_reflected_metric_germ
