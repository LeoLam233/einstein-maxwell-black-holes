import TOD2_CORNER_GNC_ACTUAL_LOG_QUADRANT_ALL_NUMERATORS_FLAT_R14
import TOD2_CORNER_GNC_ACTUAL_DOUBLE_AXIS_ZERO_EXTENSION_R2
import TOD2_CORNER_GNC_ARTIFICIAL_LOG_AXIS_LOSS_R2

namespace EMClassification.WedgeEdge
open Set Filter Function TopologicalSpace Tod4
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem gnc_actual_axis_words_agree_with_true_face_words
    (I:List Ix4) (u:SpaceTimeModel→ℝ) :
    gncActualOrdinaryWord I u=actualFaceAxisWord actualFaceAmbientAxis I u := by
  have A (i:Ix4) : actualFaceAmbientAxis i=eAxis i := by
    apply PiLp.ext
    intro j
    rw [actualFaceAmbientAxis_read]
    rfl
  induction I with
  | nil => rfl
  | cons i I ih =>
      funext x
      change fderiv ℝ (gncActualOrdinaryWord I u) x (eAxis i)=
        fderiv ℝ (actualFaceAxisWord actualFaceAmbientAxis I u) x (actualFaceAmbientAxis i)
      rw [ih,A]

theorem gnc_actual_periodic_coefficient_extends_flat_across_both_axes
    (O S₀:Set SpaceTimeModel) (o:IsOpen O) (inc:S₀⊆O)
    (T:∀x∈S₀,∀s:ℝ,x+s • eAxis 0∈S₀) (TO:∀x∈O,∀s:ℝ,x+s • eAxis 0∈O)
    (P:ℝ) (P0:0<P) (κ:ℝ) (κ0:0<κ)
    (Kc:IsCompact {x∈S₀|axisRead 0 x∈Icc (0:ℝ) P})
    (Kseg:∀x∈{x∈S₀|axisRead 0 x∈Icc (0:ℝ) P},
      MapsTo (gncActualRadialSegment x) (Icc (0:ℝ) 1) {z∈S₀|axisRead 0 z∈Icc (0:ℝ) P})
    (f:SpaceTimeModel→ℝ) (F:ContDiffOn ℝ ∞ f O)
    (Per:∀x∈O,f (x+P • eAxis 0)=f x) (Flat:∀n:ℕ,gncRealSheetVanishBelow O f n)
    (U:Opens SpaceTimeModel)
    (Room:∀z∈U,0<z 0→0<z 1→gncActualLogQuadrant κ z∈S₀)
    (Width:∀z∈U,z 0≤1 ∧ z 1≤1) :
    let h:=gncActualZeroOutsideOpenQuadrant (f ∘ gncActualLogQuadrant κ)
    ContDiffOn ℝ ∞ h U ∧∀I:List Ix4,∀z∈U,(z 0=0 ∨ z 1=0)→
      gncActualOrdinaryWord I h z=0 := by
  intro h
  let g:=f ∘ gncActualLogQuadrant κ
  have S : ContDiffOn ℝ ∞ g ((U ⊓ actualFaceSinglePositive 1) ⊓ actualFaceSinglePositive 0 : Opens SpaceTimeModel) := by
    intro x X
    have Y := inc (Room x X.1.1 X.2 X.1.2)
    exact ((F.contDiffAt (o.mem_nhds Y)).comp x
      (gnc_actual_log_quadrant_smoothAt κ x X.2)).contDiffWithinAt
  have Q (I:List Ix4) : ∃ C≥0,∀z∈U,0<z 0→0<z 1→
      |actualFaceAxisWord actualFaceAmbientAxis I g z|≤C*(z 0)^2 ∧
      |actualFaceAxisWord actualFaceAmbientAxis I g z|≤C*(z 1)^2 := by
    let n:=2+I.count (0:Ix4)+I.count (1:Ix4)
    let h₁:=gncActualLogQuadrantWordNumerator κ I f
    obtain ⟨HS,HF,HP⟩ := gnc_actual_log_quadrant_all_numerators_are_periodic_flat O o κ f F Flat P
      (fun x X=>TO x X P) Per I
    obtain ⟨C,C0,Bound⟩ := gnc_actual_original_periodic_flat_words_uniform_radial_price O S₀ o inc
      T TO P P0 Kc Kseg h₁ HS HP HF [] n
    refine ⟨C*(κ/2)^n,by positivity,?_⟩
    intro z Z A B
    let y:=gncActualLogQuadrant κ z
    have Y:=Room z Z A B
    have h₁z := Bound y Y
    change |h₁ y|≤C*|axisRead 1 y|^n at h₁z
    rw [gnc_actual_log_quadrant_true_radial_slot] at h₁z
    rw [abs_of_nonneg (by positivity : 0≤κ*axisRead 0 z*axisRead 1 z/2)] at h₁z
    have W := (gnc_actual_log_quadrant_word_numerator_and_axis_losses O o κ κ0.ne' f F I).2
      z A B (inc Y)
    have V := gnc_artificial_corner_absorbs_both_axis_losses (z 0) (z 1) κ C (h₁ y)
      A B (Width z Z).1 (Width z Z).2 κ0 C0 (I.count 0) (I.count 1) 2 h₁z
    rw [←gnc_actual_axis_words_agree_with_true_face_words I g,W]
    exact V
  obtain ⟨HS,HW⟩ := gnc_actual_double_axis_zero_extension_and_all_word_readout U g S Q
  refine ⟨HS,?_⟩
  intro I z Z X
  rw [gnc_actual_axis_words_agree_with_true_face_words I h]
  have v := HW I Z
  change actualFaceAxisWord actualFaceAmbientAxis I h z=
     gncActualZeroOutsideOpenQuadrant (actualFaceAxisWord actualFaceAmbientAxis I g) z at v
  rw [v]
  rcases X with X|X <;> simp [gncActualZeroOutsideOpenQuadrant,X]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_axis_words_agree_with_true_face_words
#print axioms EMClassification.WedgeEdge.gnc_actual_periodic_coefficient_extends_flat_across_both_axes
