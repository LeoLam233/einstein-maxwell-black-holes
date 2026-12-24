import GEODESIC_ACTUAL_PARALLEL_TRANSPORT_R4
import TOD6_HORIZON_GENERATOR_LINEAR_TRANSPORT_UNIQUE
import TOD6_HORIZON_NULL_RADICAL_R3
open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
/-- Transport one true null generator along one true sheet geodesic: comparison
with the recurrent defining normal uses the scalar ODE for g(K,L), not an
assumption that K remains a generator.  The target conclusion is valid for
*all* tangents in the original normal hyperplane. -/
theorem other_end_actual_radially_transported_null_generator_annihilates_the_entire_original_recurrent_screen
    {G:Cov2} {O:Set SpaceTimeModel} {c:ℝ→GeodesicState}
    (hc:TrueGeodesicArc G O c (Icc (0:ℝ) 1)) (hG:RegularWrittenMetric G O)
    (hSym:∀ x i j, G x i j=G x j i) (K L:ℝ→SpaceTimeModel) (η:ℝ→ℝ)
    (hK:ParallelAlong G c K) (hη:ContinuousOn η (Icc (0:ℝ) 1))
    (hL:∀ t∈Icc (0:ℝ) 1, CovDerivAt G c L (η t • L t) t)
    (hKL:chartB G (c 0).1 (K 0) (L 0)=0) (hKK:chartB G (c 0).1 (K 0) (K 0)=0)
    (hLight:∀ t∈Icc (0:ℝ) 1, let B:=chartB G (c t).1
      (∀ u v,B u v=B v u) ∧ B (L t) (L t)=0 ∧ (∃ z,B (L t) z≠0) ∧
      ∃ U V, LightScreen B (L t) U V) :
    ∀ t∈Icc (0:ℝ) 1, let B:=chartB G (c t).1
      B (K t) (K t)=0 ∧ B (K t) (L t)=0 ∧ ∀ w,B (L t) w=0 → B (K t) w=0 := by
  let F := fun t:ℝ => chartB G (c t).1 (K t) (L t)
  let A := fun t:ℝ => η t • (ContinuousLinearMap.id ℝ ℝ)
  have hA : ContinuousOn A (Icc (0:ℝ) 1) := hη.smul continuousOn_const
  have hF (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : HasDerivAt F (A t (F t)) t := by
    have h := hc.cov_pairing hG hSym ht (hK t ht) (hL t ht)
    simpa only [F,A,map_zero,zero_apply,zero_add,map_smul,smul_eq_mul,smul_apply,ContinuousLinearMap.id_apply] using h
  have hZ (t:ℝ) (_:t∈Icc (0:ℝ) 1) : HasDerivAt (fun _:ℝ => (0:ℝ)) (A t 0) t := by
    rw [map_zero]; exact hasDerivAt_const t _
  have hpair := horizon_generator_linear_transport_unique A F (fun _:ℝ => (0:ℝ)) hA hF hZ hKL
  intro t ht
  obtain ⟨hB,hLL,⟨z,hz⟩,U,V,hUV⟩ := hLight t ht
  have hkk := (hc.parallel_pairing hG hSym hK hK ht).trans hKK
  have hkl : chartB G (c t).1 (K t) (L t)=0 := hpair ht
  exact ⟨hkk,hkl,horizon_null_radical_of_zero_square _ (L t) U V (K t) hUV hB hLL hz
    ((hB _ _).trans hkl) hkk⟩

end
end EMClassification
#print axioms EMClassification.other_end_actual_radially_transported_null_generator_annihilates_the_entire_original_recurrent_screen
