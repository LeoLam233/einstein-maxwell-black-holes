import TOD2_CORNER_GNC_ACTUAL_LOG_QUADRANT_ORDINARY_WORD_STEP_R9
import TOD2_CORNER_GNC_ACTUAL_PERIODIC_RADIAL_PRICES_ALL_TIMES_R2

namespace EMClassification.WedgeEdge
open Set Filter Function
open scoped ContDiff Topology BigOperators
noncomputable section
set_option autoImplicit false

def gncActualLogQuadrantWordNumerator (κ:ℝ) :
    List Ix4→(SpaceTimeModel→ℝ)→SpaceTimeModel→ℝ
  | [], h => h
  | i::I, h => gncActualLogQuadrantNumerator κ (I.count 0) (I.count 1) i
      (gncActualLogQuadrantWordNumerator κ I h)

theorem gnc_actual_log_quadrant_numerator_is_smooth
    (O:Set SpaceTimeModel) (o:IsOpen O) (κ:ℝ) (p q:ℕ) (i:Ix4)
    (h:SpaceTimeModel→ℝ) (H:ContDiffOn ℝ ∞ h O) :
    ContDiffOn ℝ ∞ (gncActualLogQuadrantNumerator κ p q i h) O := by
  have D (i:Ix4) := gnc_actual_smooth_partial_on_open h O o H i
  have R : ContDiffOn ℝ ∞ (axisRead 1) O := (axisRead 1).contDiff.contDiffOn
  by_cases I:i=0
  · have E : gncActualLogQuadrantNumerator κ p q i h=
        (fun x=>κ⁻¹*chartPartial h x 0+axisRead 1 x*chartPartial h x 1-(p:ℝ)*h x) := by
      funext x
      unfold gncActualLogQuadrantNumerator
      rw [ite_eq_left I]
    rw [E]
    exact ((contDiffOn_const.mul (D 0)).add (R.mul (D 1))).sub (contDiffOn_const.mul H)
  · by_cases J:i=1
    · have E : gncActualLogQuadrantNumerator κ p q i h=
          (fun x=>axisRead 1 x*chartPartial h x 1-(q:ℝ)*h x) := by
        funext x
        unfold gncActualLogQuadrantNumerator
        rw [ite_eq_right I,ite_eq_left J]
      rw [E]
      exact (R.mul (D 1)).sub (contDiffOn_const.mul H)
    · have E : gncActualLogQuadrantNumerator κ p q i h=(fun x=>chartPartial h x i) := by
        funext x
        unfold gncActualLogQuadrantNumerator
        rw [ite_eq_right I,ite_eq_right J]
      rw [E]
      exact D i

theorem gnc_actual_log_quadrant_word_numerator_and_axis_losses
    (O:Set SpaceTimeModel) (o:IsOpen O) (κ:ℝ) (κ0:κ≠0)
    (h:SpaceTimeModel→ℝ) (H:ContDiffOn ℝ ∞ h O) (I:List Ix4) :
    ContDiffOn ℝ ∞ (gncActualLogQuadrantWordNumerator κ I h) O ∧
    ∀z:SpaceTimeModel,0<axisRead 0 z→0<axisRead 1 z→gncActualLogQuadrant κ z∈O→
      gncActualOrdinaryWord I (h ∘ gncActualLogQuadrant κ) z =
        gncActualLogQuadrantWithAxisPowers κ (I.count 0) (I.count 1)
          (gncActualLogQuadrantWordNumerator κ I h) z := by
  let Pos := {z:SpaceTimeModel|0<axisRead 0 z ∧ 0<axisRead 1 z}
  let V := Pos ∩ (gncActualLogQuadrant κ) ⁻¹' O
  have Po : IsOpen Pos :=
    (isOpen_lt continuous_const (axisRead 0).continuous).inter
      (isOpen_lt continuous_const (axisRead 1).continuous)
  have Ph : ContinuousOn (gncActualLogQuadrant κ) Pos := fun x X=>
    (gnc_actual_log_quadrant_smoothAt κ x X.1).continuousAt.continuousWithinAt
  have Vo : IsOpen V := Ph.isOpen_inter_preimage Po o
  induction I with
  | nil =>
      refine ⟨H,fun z _ _ _=>?_⟩
      simp [gncActualOrdinaryWord,gncActualLogQuadrantWordNumerator,gncActualLogQuadrantWithAxisPowers,Function.comp_apply]
  | cons i I ih =>
      let p:=I.count (0:Ix4)
      let q:=I.count (1:Ix4)
      let n:=gncActualLogQuadrantWordNumerator κ I h
      refine ⟨gnc_actual_log_quadrant_numerator_is_smooth O o κ p q i n ih.1,?_⟩
      intro z A B Z
      have M : z∈V:=⟨⟨A,B⟩,Z⟩
      have L : gncActualOrdinaryWord I (h ∘ gncActualLogQuadrant κ)=ᶠ[𝓝 z]
          gncActualLogQuadrantWithAxisPowers κ p q n := by
        filter_upwards [Vo.mem_nhds M] with w W
        exact ih.2 w W.1.1 W.1.2 W.2
      have D : DifferentiableAt ℝ n (gncActualLogQuadrant κ z) :=
        (ih.1.contDiffAt (o.mem_nhds Z)).differentiableAt (by simp)
      change chartPartial (gncActualOrdinaryWord I (h ∘ gncActualLogQuadrant κ)) z i=_
      have E : chartPartial (gncActualOrdinaryWord I (h ∘ gncActualLogQuadrant κ)) z i =
          chartPartial (gncActualLogQuadrantWithAxisPowers κ p q n) z i := by
        unfold chartPartial
        rw [L.fderiv_eq]
      rw [E,gnc_actual_one_ordinary_word_loses_exactly_its_axis_power κ κ0 p q n z A B D i]
      have length (j:Ix4) : (i::I).count j=I.count j+(if i=j then 1 else 0) := by
        by_cases K:i=j
        · subst j
          simp [Nat.add_comm]
        · simp [K]
      change gncActualLogQuadrantWithAxisPowers κ (p+(if i=0 then 1 else 0))
        (q+(if i=1 then 1 else 0)) (gncActualLogQuadrantNumerator κ p q i n) z=
          gncActualLogQuadrantWithAxisPowers κ ((i::I).count 0) ((i::I).count 1)
            (gncActualLogQuadrantNumerator κ p q i n) z
      rw [length 0,length 1]

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_log_quadrant_numerator_is_smooth
#print axioms EMClassification.WedgeEdge.gnc_actual_log_quadrant_word_numerator_and_axis_losses
