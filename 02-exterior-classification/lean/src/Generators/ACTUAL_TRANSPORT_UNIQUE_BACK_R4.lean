import TOD6_HORIZON_GENERATOR_ACTUAL_TRANSPORT_RADIAL_UNIQUE

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- The real augmented geodesic/parallel-transport equation is
reversible: reverse the genuine velocity, not the transported vector. -/
theorem generator_transport_arc_unique_back
    (G : Cov2) (O : Set SpaceTimeModel) {f g : ℝ → GeneratorTransportState} {a b : ℝ}
    (hG : ∀ q : GeneratorTransportState, q.1.1 ∈ O →
      ContDiffAt ℝ 1 (generatorTransportVector G) q)
    (hf : ∀ t ∈ Icc a b, (f t).1.1 ∈ O ∧ HasDerivAt f (generatorTransportVector G (f t)) t)
    (hg : ∀ t ∈ Icc a b, (g t).1.1 ∈ O ∧ HasDerivAt g (generatorTransportVector G (g t)) t)
    (hb : f b = g b) : EqOn f g (Icc a b) := by
  let R := fun t : ℝ => a+b-t
  let rev := fun (u : ℝ → GeneratorTransportState) t => generatorTransportScale (-1) (u (R t))
  have hR (t : ℝ) (ht : t ∈ Icc a b) : R t ∈ Icc a b :=
    ⟨by dsimp [R]; linarith [ht.2],by dsimp [R]; linarith [ht.1]⟩
  have hD (u : ℝ → GeneratorTransportState)
      (hu : ∀ t ∈ Icc a b, (u t).1.1 ∈ O ∧ HasDerivAt u (generatorTransportVector G (u t)) t)
      (t : ℝ) (ht : t ∈ Icc a b) :
      ((rev u) t).1.1 ∈ O ∧ HasDerivAt (rev u) (generatorTransportVector G ((rev u) t)) t := by
    refine ⟨(hu _ (hR t ht)).1,?_⟩
    have hR' : HasDerivAt R (-1) t := by
      exact (hasDerivAt_id t).const_sub (a+b)
    have he := (generatorTransportScale (-1)).hasFDerivAt.comp_hasDerivAt t
      ((hu _ (hR t ht)).2.scomp t hR')
    rw [map_smul,generator_transport_scale_equation] at he
    exact he
  have hA : rev f a = rev g a := by
    unfold rev R
    rw [show a+b-a=b by ring,hb]
  intro t ht
  have he := generator_transport_arc_unique G O hG (hD f hf) (hD g hg) hA (hR t ht)
  have hRR : R (R t) = t := by dsimp [R]; ring
  change generatorTransportScale (-1) (f (R (R t))) =
    generatorTransportScale (-1) (g (R (R t))) at he
  rw [hRR] at he
  have he' := congrArg (generatorTransportScale (-1 : ℝ)⁻¹) he
  have hL (q : GeneratorTransportState) :
      generatorTransportScale (-1 : ℝ)⁻¹ (generatorTransportScale (-1) q) = q := by
    simpa only [inv_neg,inv_one] using generator_transport_scale_inv (-1 : ℝ) (by norm_num) q
  exact (hL _).symm.trans (he'.trans (hL _))

end
end EMClassification
#print axioms EMClassification.generator_transport_arc_unique_back
