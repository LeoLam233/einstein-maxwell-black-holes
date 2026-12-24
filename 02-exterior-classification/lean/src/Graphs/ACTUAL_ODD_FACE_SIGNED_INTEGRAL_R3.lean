import TOD4_GRAPH_ACTUAL_ODD_FACE_SLAB_R3

/-! Split the true chart integral across the original
measure-null face, and change variables in the negative
half by its exact volume-preserving reflection. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology BigOperators ContDiff
noncomputable section

def actualGraphFaceHalf : Set SpaceModel := {x|0<x 0}

theorem actualGraphFaceHalf_open : IsOpen actualGraphFaceHalf :=
  isOpen_lt continuous_const ((show SpaceModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix3=>ℝ) 0).continuous)

theorem actualGraphFace_actual_signed_integral_split
    (f : SpaceModel→ℝ) (F : Integrable f volume) :
    (∫ x,f x)=∫ x in actualGraphFaceHalf,(f x+f (actualGraphFaceReflect x)) := by
  let P := actualGraphFaceHalf
  let N : Set SpaceModel := {x|x 0<0}
  let J := actualGraphFaceReflect
  have hP : MeasurableSet P := actualGraphFaceHalf_open.measurableSet
  have hN : MeasurableSet N := (isOpen_lt
    ((show SpaceModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix3=>ℝ) 0).continuous) continuous_const).measurableSet
  have mp := J.measurePreserving
  have xJ (x : SpaceModel) : J x 0= -x 0 := by simp [J,actualGraphFaceReflect_slot,actualGraphFaceSign]
  have test (x : SpaceModel) : (N.indicator f ∘ J) x=P.indicator (f ∘ J) x := by
    change N.indicator f (J x)=P.indicator (f∘J) x
    have q : J x∈N↔x∈P := by change J x 0<0↔0<x 0; rw [xJ,neg_lt_zero]
    by_cases hx : x∈P
    · rw [indicator_of_mem (q.mpr hx),indicator_of_mem hx]
      rfl
    · rw [indicator_of_notMem (fun t=>hx (q.mp t)),indicator_of_notMem hx]
  have I := mp.integral_comp J.toHomeomorph.measurableEmbedding (N.indicator f)
  have neg : (∫ x in N,f x)=∫ x in P,f (J x) := by
    change (∫ x in N,f x)=∫ x in P,(f∘J) x
    rw [←integral_indicator hN,←integral_indicator hP,←funext test]
    exact I.symm
  have ae : f=ᵐ[volume] fun x=>P.indicator f x+N.indicator f x := by
    filter_upwards [actualGraphFace_ae_nonzero_normal] with x hx
    rcases lt_or_gt_of_ne hx with h|h
    · have a : x∉P := not_lt_of_ge h.le
      have b : x∈N := h
      rw [indicator_of_notMem a,indicator_of_mem b,zero_add]
    · have a : x∈P := h
      have b : x∉N := not_lt_of_ge h.le
      rw [indicator_of_mem a,indicator_of_notMem b,add_zero]
  have FR : Integrable (f∘J) volume := (mp.integrable_comp_emb J.toHomeomorph.measurableEmbedding).mpr F
  calc
    _ = ∫ x,P.indicator f x+N.indicator f x := integral_congr_ae ae
    _ = (∫ x in P,f x)+(∫ x in N,f x) := by
      rw [integral_add (F.indicator hP) (F.indicator hN),integral_indicator hP,integral_indicator hN]
    _ = _ := by
      rw [neg]
      change (∫ x in P,f x)+(∫ x in P,(f∘J) x)=∫ x in P,(f x+(f∘J) x)
      exact (integral_add F.integrableOn FR.integrableOn).symm

theorem actualGraphFace_actual_weak_integral_is_odd_half
    (F : SpaceModel→Ix3→ℝ) (G ψ : SpaceModel→ℝ) (hψ : Differentiable ℝ ψ)
    (hF : ∀ x i,F (actualGraphFaceReflect x) i= -(actualGraphFaceSign i)*F x i)
    (hG : ∀ x,G (actualGraphFaceReflect x)= -G x)
    (I : Integrable (stationaryGraphWeakIntegrand F G ψ) volume) :
    (∫ x,stationaryGraphWeakIntegrand F G ψ x)=
      ∫ x in actualGraphFaceHalf,stationaryGraphWeakIntegrand F G
        (fun y=>ψ y-ψ (actualGraphFaceReflect y)) x := by
  rw [actualGraphFace_actual_signed_integral_split _ I]
  apply integral_congr_ae
  exact Eventually.of_forall (actualGraphFaceReflect_actual_odd_test F G ψ hψ hF hG)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraphFaceHalf_open
#print axioms EMClassification.Tod4.actualGraphFace_actual_signed_integral_split
#print axioms EMClassification.Tod4.actualGraphFace_actual_weak_integral_is_odd_half