import TOD6_HORIZON_GENERATOR_TUBE_RADIAL_TAYLOR_R3

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section
variable {P : Type*} [TopologicalSpace P]

/-- One first-radial-derivative constant works over every point of
the same compact screen-frame family. The constant is chosen
before the particular generator time and before its radius. -/
theorem horizon_generator_compact_radial_first_order_price
    (K : Set P) (hK : IsCompact K) (R : ℝ) (hR : 0 ≤ R)
    (F D : P × ℝ → ℝ)
    (hF : ContinuousOn F (K ×ˢ Icc 0 R))
    (hD : ContinuousOn D (K ×ˢ Icc 0 R))
    (hDer : ∀ p ∈ K, ∀ r ∈ Ioo (0:ℝ) R, HasDerivAt (fun s => F (p,s)) (D (p,r)) r) :
    ∃ C ≥ 0, ∀ p ∈ K, ∀ r ∈ Icc (0:ℝ) R,
      |F (p,r)-F (p,0)| ≤ C*r := by
  have hComp := hK.prod (isCompact_Icc (a := (0:ℝ)) (b := R))
  by_cases hne : K.Nonempty
  · obtain ⟨p,hp⟩ := hne
    have hNE : (K ×ˢ Icc 0 R).Nonempty := ⟨(p,0),hp,le_rfl,hR⟩
    obtain ⟨q,hq,hTop⟩ := hComp.exists_isMaxOn hNE (continuous_abs.comp_continuousOn hD)
    let C := |D q|
    refine ⟨C,abs_nonneg _,?_⟩
    intro p hp r hr
    have hR' : Icc (0:ℝ) r ⊆ Icc 0 R := Icc_subset_Icc le_rfl hr.2
    have hR'' : Ioo (0:ℝ) r ⊆ Ioo 0 R := fun _ hz => ⟨hz.1,hz.2.trans_le hr.2⟩
    have hP : ContinuousOn (fun s : ℝ => (p,s)) (Icc 0 r) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hMap : MapsTo (fun s : ℝ => (p,s)) (Icc 0 r) (K ×ˢ Icc 0 R) :=
      fun _ hs => ⟨hp,hR' hs⟩
    have h := original_wedge_interval_motion (fun s => F (p,s)) (fun s => D (p,s)) r C hr.1
      (hF.comp hP hMap) (hD.comp hP hMap) (fun s hs => hDer p hp s (hR'' hs))
      (fun s hs => by rw [Real.norm_eq_abs]; exact hTop (hMap hs))
    simpa only [Real.norm_eq_abs,mul_comm] using h
  · refine ⟨0,le_rfl,fun p hp => (hne ⟨p,hp⟩).elim⟩

end
end EMClassification
#print axioms EMClassification.horizon_generator_compact_radial_first_order_price
