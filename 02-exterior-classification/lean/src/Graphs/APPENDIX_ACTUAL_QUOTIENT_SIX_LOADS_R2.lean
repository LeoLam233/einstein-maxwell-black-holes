import TOD4_GRAPH_APPENDIX_ACTUAL_CHORD_AVERAGE_R4
import TOD4_GRAPH_APPENDIX_ACTUAL_SCALED_WEAK_GAP_R3

/-! C30R L6048: the exact six averaged coefficients of one original
quasilinear graph. The data F and G are evaluated at the very same
true (x,u,Du) jet before and after translation. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric
open scoped Topology BigOperators ContDiff Interval
noncomputable section

theorem actualGraph_chord_slope_is_diff_quotient_gradient
    (u : SpaceModel→ℝ) (x e : SpaceModel) (h : ℝ)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ u (x+h • e)) (j : Ix3) :
    (h⁻¹ • (actualGraphSpatialLiftSlope u (x+h • e)-actualGraphSpatialLiftSlope u x) : SpaceModel) j=
      fderiv ℝ (actualGraphDifferenceQuotient u e h) x (horizonWrittenBasis j) := by
  rw [actualGraph_difference_quotient_same_gradient u x e h hu hv]
  change h⁻¹*(fderiv ℝ u (x+h • e) (horizonWrittenBasis j)-
    fderiv ℝ u x (horizonWrittenBasis j))=_
  rw [div_eq_mul_inv,mul_comm]

theorem actualGraph_original_flux_difference_full_chord
    (F : ActualGraphFullJet→ℝ) (u : SpaceModel→ℝ) (x e : SpaceModel) (h : ℝ)
    (hh : h≠0) (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ u (x+h • e))
    (hDiff : ∀ t∈Icc (0:ℝ) 1,DifferentiableAt ℝ F (actualGraphOriginalChord u e h x t))
    (hC : ContinuousOn (fun t=>fderiv ℝ F (actualGraphOriginalChord u e h x t)) (Icc (0:ℝ) 1)) :
    let w := actualGraphDifferenceQuotient u e h
    let a := actualGraphChordAverage F u e h
    (F (actualGraphFullJetDisplay u (x+h • e))-F (actualGraphFullJetDisplay u x))/h=
      a (e,0,0) x+w x*a (0,1,0) x+
        ∑ j : Ix3,a (0,0,endUnitAxis j) x*fderiv ℝ w x (horizonWrittenBasis j) := by
  intro w a
  let q : SpaceModel := h⁻¹ • (actualGraphSpatialLiftSlope u (x+h • e)-actualGraphSpatialLiftSlope u x)
  let J := actualGraphFullJetDisplay u x
  have E (t : ℝ) : actualGraphOriginalChord u e h x t=actualGraphFullJetSegment J (e,w x,q) h t :=
    actualGraph_original_chord_exact_segment u x e h hh t
  have endp : actualGraphFullJetDisplay u (x+h • e)=J+h • (e,w x,q) := by
    have H := E 1
    simpa only [actualGraphOriginalChord,actualGraphFullJetSegment,sub_self,zero_smul,one_smul,
      zero_add,one_mul] using H
  have hDiff' (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      DifferentiableAt ℝ F (actualGraphFullJetSegment J (e,w x,q) h t) := by
    rw [←E]
    exact hDiff t ht
  have hC' : ContinuousOn (fun t=>fderiv ℝ F (actualGraphFullJetSegment J (e,w x,q) h t))
        (Icc (0:ℝ) 1) := by
    simp_rw [←E]
    exact hC
  have H := actualGraph_full_jet_secant_three_slots F J e q (w x) h hh hDiff' hC'
  rw [←endp] at H
  simp_rw [←E] at H
  change _=a (e,0,0) x+w x*a (0,1,0) x+∑ j : Ix3,a (0,0,endUnitAxis j) x*q j at H
  simp_rw [show ∀ j : Ix3,q j=fderiv ℝ w x (horizonWrittenBasis j) from
    actualGraph_chord_slope_is_diff_quotient_gradient u x e h hu hv] at H
  exact H

theorem actualGraph_quotient_inhomogeneous_reads
    (F : Ix3→ActualGraphFullJet→ℝ) (G : ActualGraphFullJet→ℝ)
    (u : SpaceModel→ℝ) (x e : SpaceModel) (h : ℝ) (hh : h≠0)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ u (x+h • e))
    (hd : ∀ i t,t∈Icc (0:ℝ) 1→DifferentiableAt ℝ (F i) (actualGraphOriginalChord u e h x t))
    (hC : ∀ i,ContinuousOn (fun t=>fderiv ℝ (F i) (actualGraphOriginalChord u e h x t)) (Icc (0:ℝ) 1))
    (gd : ∀ t,t∈Icc (0:ℝ) 1→DifferentiableAt ℝ G (actualGraphOriginalChord u e h x t))
    (gC : ContinuousOn (fun t=>fderiv ℝ G (actualGraphOriginalChord u e h x t)) (Icc (0:ℝ) 1))
    (φ : SpaceModel→ℝ) :
    let w := actualGraphDifferenceQuotient u e h
    let a := fun i=>actualGraphChordAverage (F i) u e h
    let g := actualGraphChordAverage G u e h
    let A := fun y i j=>a i (0,0,endUnitAxis j) y
    let P := fun y i=>a i (e,0,0) y+w y*a i (0,1,0) y
    let c := fun y i=>g (0,0,endUnitAxis i) y
    let Q := fun y=>g (e,0,0) y+w y*g (0,1,0) y
    stationaryGraphWeakIntegrand
      (fun y i=>(F i (actualGraphFullJetDisplay u (y+h • e))-F i (actualGraphFullJetDisplay u y))/h)
      (fun y=>(G (actualGraphFullJetDisplay u (y+h • e))-G (actualGraphFullJetDisplay u y))/h) φ x=
      actualGraphInhomogeneousIntegrand A P c Q w φ x := by
  intro w a g A P c Q
  have hf (i : Ix3) := actualGraph_original_flux_difference_full_chord (F i) u x e h hh hu hv (hd i) (hC i)
  have hg := actualGraph_original_flux_difference_full_chord G u x e h hh hu hv gd gC
  unfold stationaryGraphWeakIntegrand actualGraphInhomogeneousIntegrand
  simp_rw [hf,hg]
  have axis (i : Ix3) : endUnitAxis i=horizonWrittenBasis i := endUnitAxis_basis i
  simp_rw [axis]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    dsimp only [A,P,a,w]
    simp_rw [axis]
    ring
  · dsimp only [c,Q,g,w]
    simp_rw [axis]
    ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_chord_slope_is_diff_quotient_gradient
#print axioms EMClassification.Tod4.actualGraph_original_flux_difference_full_chord
#print axioms EMClassification.Tod4.actualGraph_quotient_inhomogeneous_reads
