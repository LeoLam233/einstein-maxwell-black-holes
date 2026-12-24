import GEODESIC_ACTUAL_SPRAY_UNIQUENESS_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_TRANSPORT_RESCALE

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

theorem generator_transport_arc_unique
    (G : Cov2) (O : Set SpaceTimeModel) {f g : ℝ → GeneratorTransportState} {a b : ℝ}
    (hG : ∀ q : GeneratorTransportState, q.1.1 ∈ O →
      ContDiffAt ℝ 1 (generatorTransportVector G) q)
    (hf : ∀ t ∈ Icc a b, (f t).1.1 ∈ O ∧ HasDerivAt f (generatorTransportVector G (f t)) t)
    (hg : ∀ t ∈ Icc a b, (g t).1.1 ∈ O ∧ HasDerivAt g (generatorTransportVector G (g t)) t)
    (ha : f a = g a) : EqOn f g (Icc a b) := by
  have hfc : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).2.continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).2.continuousAt.continuousWithinAt
  let K := f '' Icc a b ∪ g '' Icc a b
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn hfc).union
    (isCompact_Icc.image_of_continuousOn hgc)
  have hL : LocallyLipschitzOn K (generatorTransportVector G) := by
    intro x hx
    have hxO : x.1.1 ∈ O := by
      rcases hx with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩
      · exact (hf t ht).1
      · exact (hg t ht).1
    obtain ⟨L,U,hU,hLU⟩ := (hG x hxO).exists_lipschitzOnWith
    exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hU,hLU⟩
  obtain ⟨L,hL'⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK hL
  refine ODE_solution_unique_of_mem_Icc_right
    (v:=fun _ => generatorTransportVector G) (s:=fun _ => K) (fun _ _ => hL')
    hfc ?_ ?_ hgc ?_ ?_ ha
  · exact fun t ht => (hf t (Ico_subset_Icc_self ht)).2.hasDerivWithinAt
  · exact fun t ht => Or.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩
  · exact fun t ht => (hg t (Ico_subset_Icc_self ht)).2.hasDerivWithinAt
  · exact fun t ht => Or.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩

theorem generator_transport_radial_endpoint_is_same_arc
    (G : Cov2) (O : Set SpaceTimeModel) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1)
    (hG : ∀ q : GeneratorTransportState, q.1.1 ∈ O →
      ContDiffAt ℝ 1 (generatorTransportVector G) q)
    (f g : ℝ → GeneratorTransportState)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, (f t).1.1 ∈ O ∧ HasDerivAt f (generatorTransportVector G (f t)) t)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, (g t).1.1 ∈ O ∧ HasDerivAt g (generatorTransportVector G (g t)) t)
    (h0 : g 0 = generatorTransportScale r (f 0)) :
    g 1 = generatorTransportScale r (f r) := by
  let F := fun t => generatorTransportScale r (f (r*t))
  have hF (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      (F t).1.1 ∈ O ∧ HasDerivAt F (generatorTransportVector G (F t)) t := by
    obtain ⟨hIn,hD⟩ := hf (r*t) ⟨mul_nonneg hr.1 ht.1,
      (mul_le_mul_of_nonneg_left ht.2 hr.1).trans (by simpa only [mul_one] using hr.2)⟩
    exact ⟨hIn,generator_transport_rescaled_arc_at G f r t hD⟩
  have he : F 0 = g 0 := by simpa only [F,mul_zero] using h0.symm
  exact (generator_transport_arc_unique G O hG hg hF he.symm
    (show (1:ℝ) ∈ Icc 0 1 from ⟨by norm_num,le_rfl⟩)).trans (by simp only [F,mul_one])

end
end EMClassification
#print axioms EMClassification.generator_transport_arc_unique
#print axioms EMClassification.generator_transport_radial_endpoint_is_same_arc