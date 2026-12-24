import TOD2_CORNER_GNC_ACTUAL_TANGENTIAL_SHEET_FILTRATION_R2
import TOD2_CORNER_GNC_ACTUAL_PERIODIC_RADIAL_FACTOR_R6
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Quantitative arbitrary radial gain for every actual coordinate
word on one compact original Gaussian-null fundamental segment.
The estimates use the true radius of each point, not distance to
a single chosen base point. -/
namespace EMClassification.WedgeEdge
open Set Filter Function Metric
open EMClassification.Tod3.StationaryRicci
open scoped ContDiff Topology
noncomputable section
set_option autoImplicit false

def gncActualOrdinaryWord : List Ix4→(SpaceTimeModel→ℝ)→SpaceTimeModel→ℝ
  | [],f=>f
  | i::I,f=>fun x=>chartPartial (gncActualOrdinaryWord I f) x i

theorem gnc_actual_ordinary_word_smoothOn_and_all_orders_flat
    (O:Set SpaceTimeModel) (o:IsOpen O) (f:SpaceTimeModel→ℝ)
    (F:ContDiffOn ℝ ∞ f O) (H:∀n:ℕ,gncRealSheetVanishBelow O f n) (I:List Ix4) :
    ContDiffOn ℝ ∞ (gncActualOrdinaryWord I f) O ∧
      ∀n:ℕ,gncRealSheetVanishBelow O (gncActualOrdinaryWord I f) n := by
  induction I with
  | nil => exact ⟨F,H⟩
  | cons i I ih =>
      refine ⟨gnc_actual_smooth_partial_on_open _ O o ih.1 i,fun n=>?_⟩
      by_cases E:i=1
      · subst i
        exact gnc_actual_real_sheet_radial_derivative_costs_one_order _ _ _ (ih.2 (n+1))
      · exact gnc_actual_real_sheet_tangential_derivative_preserves_order _ O o ih.1 n i E (ih.2 n)

set_option maxHeartbeats 1600000 in
theorem gnc_actual_original_flat_scalar_has_every_compact_radial_price
    (O K:Set SpaceTimeModel) (o:IsOpen O) (ko:K⊆O) (Kc:IsCompact K)
    (seg:∀x∈K,MapsTo (gncActualRadialSegment x) (Icc (0:ℝ) 1) K) :
    ∀n:ℕ,∀f:SpaceTimeModel→ℝ,ContDiffOn ℝ ∞ f O→
      (∀m:ℕ,gncRealSheetVanishBelow O f m)→
      ∃C≥0,∀x∈K,|f x|≤C * |axisRead 1 x|^n := by
  intro n
  induction n with
  | zero =>
      intro f F _
      obtain ⟨B,E⟩ := Kc.bddAbove_image ((F.continuousOn.mono ko).abs)
      refine ⟨max B 0,le_max_right _ _,fun x X=>?_⟩
      rw [pow_zero,mul_one]
      exact (E (mem_image_of_mem _ X)).trans (le_max_left _ _)
  | succ n ih =>
      intro f F H
      obtain ⟨C,C0,BD⟩ := ih (fun x=>chartPartial f x 1)
        (gnc_actual_smooth_partial_on_open f O o F 1)
        (fun m=>gnc_actual_real_sheet_radial_derivative_costs_one_order f O m (H (m+1)))
      refine ⟨C,C0,fun x X=>?_⟩
      let r:=axisRead 1 x
      let y:=gncActualRadialFoot x
      let γ:=gncActualRadialSegment x
      have er : axisRead 1 (eAxis 1)=1 := by simp [axisRead,eAxis]
      have y0 : axisRead 1 y=0 := by
        unfold y gncActualRadialFoot
        rw [map_sub,map_smul,er,smul_eq_mul,mul_one,sub_self]
      have G0 : γ 0=y := by simp [γ,y,gncActualRadialSegment]
      have G1 : γ 1=x := by simp [γ,gncActualRadialSegment,gncActualRadialFoot]
      have rg (t:ℝ) : axisRead 1 (γ t)=t*r := by
        change axisRead 1 (y+t • (r • eAxis 1))=_
        rw [map_add,map_smul,map_smul,y0,er,zero_add,smul_eq_mul,smul_eq_mul,mul_one]
      have D (t:ℝ) : HasDerivAt γ (r • eAxis 1) t := by
        have E := ((hasDerivAt_id t).smul_const (r • eAxis 1)).const_add y
        have Eq : γ=(fun s:ℝ=>y+s • (r • eAxis 1)) := by
          funext s
          rfl
        rw [Eq]
        simpa using E
      have DY (t:ℝ) (T:t∈Icc (0:ℝ) 1) :
          HasDerivAt (f ∘ γ) (r*chartPartial f (γ t) 1) t := by
        have E := (F.contDiffAt (o.mem_nhds (ko (seg x X T)))).differentiableAt (by simp)
        have G := E.hasFDerivAt.comp_hasDerivAt t (D t)
        rw [map_smul,smul_eq_mul] at G
        exact G
      have B (t:ℝ) (T:t∈Icc (0:ℝ) 1) : |r*chartPartial f (γ t) 1|≤C * |r|^(n+1) := by
        have Q := BD (γ t) (seg x X T)
        rw [rg t,abs_mul,abs_of_nonneg T.1] at Q
        have G : (t * |r|)^n≤|r|^n :=
          pow_le_pow_left₀ (mul_nonneg T.1 (abs_nonneg _)) (mul_le_of_le_one_left (abs_nonneg _) T.2) _
        rw [abs_mul]
        calc
          _≤|r| * (C * |r|^n) := mul_le_mul_of_nonneg_left (Q.trans (mul_le_mul_of_nonneg_left G C0)) (abs_nonneg _)
          _=C * |r|^(n+1) := by rw [pow_succ];ring
      have T := norm_image_sub_le_of_norm_deriv_le_segment_01'
        (f:=f ∘ γ) (fun t ht=>(DY t ht).hasDerivWithinAt)
        (fun t ht=>by rw [Real.norm_eq_abs];exact B t ⟨ht.1,ht.2.le⟩)
      have YK : y∈K := G0 ▸ seg x X (by norm_num : (0:ℝ)∈Icc 0 1)
      have Z : f y=0 := H 1 y (ko YK) y0 0 (by decide)
      simpa only [Function.comp_apply,G0,G1,Z,sub_zero,Real.norm_eq_abs,r] using T

theorem gnc_actual_original_every_arbitrary_word_has_compact_radial_price
    (O K:Set SpaceTimeModel) (o:IsOpen O) (ko:K⊆O) (Kc:IsCompact K)
    (seg:∀x∈K,MapsTo (gncActualRadialSegment x) (Icc (0:ℝ) 1) K)
    (f:SpaceTimeModel→ℝ) (F:ContDiffOn ℝ ∞ f O)
    (H:∀n:ℕ,gncRealSheetVanishBelow O f n) (I:List Ix4) (n:ℕ) :
    ∃C≥0,∀x∈K,|gncActualOrdinaryWord I f x|≤C * |axisRead 1 x|^n := by
  obtain ⟨S,P⟩ := gnc_actual_ordinary_word_smoothOn_and_all_orders_flat O o f F H I
  exact gnc_actual_original_flat_scalar_has_every_compact_radial_price O K o ko Kc seg n _ S P

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_ordinary_word_smoothOn_and_all_orders_flat
#print axioms EMClassification.WedgeEdge.gnc_actual_original_every_arbitrary_word_has_compact_radial_price

