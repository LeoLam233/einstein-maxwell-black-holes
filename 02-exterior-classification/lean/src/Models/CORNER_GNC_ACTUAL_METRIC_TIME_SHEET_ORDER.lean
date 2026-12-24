import TOD2_CORNER_GNC_ACTUAL_CHRISTOFFEL_TOP_SUPPORT_FROM_SAME_G

/-! GNC induction supply: independence of the six actual
coefficients through order m−1 gives Pᵣμ=0, Pᵥμ at order m+1,
and the same physical screen entries at order m. -/
namespace EMClassification.WedgeEdge
open Set Filter EMClassification.Tod3.StationaryRicci
open EMClassification.Tod3.StationaryPrimitive
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def gncActualTimePartial (f:SpaceTimeModel→ℝ) : SpaceTimeModel→ℝ :=
  fun z=>chartPartial f z 0

theorem gnc_actual_radius_time_partial_zero (x:SpaceTimeModel) :
    chartPartial (axisRead 1) x 0=0 := by
  change fderiv ℝ (fun z=>axisRead 1 z) x (eAxis 0)=0
  rw [(axisRead 1).hasFDerivAt.fderiv]
  simp [axisRead,eAxis]

theorem gnc_actual_first_time_partial_of_r_factor
    (f:SpaceTimeModel→ℝ) (x:SpaceTimeModel) (F:DifferentiableAt ℝ f x) :
    gncActualTimePartial (fun z=>axisRead 1 z*f z) x=axisRead 1 x*gncActualTimePartial f x := by
  unfold gncActualTimePartial
  rw [actual_written_partial_mul _ _ _ _ (axisRead 1).differentiableAt F,gnc_actual_radius_time_partial_zero]
  ring

theorem gnc_actual_first_time_sheet_rank_gains_one
    (f:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O)
    (F:ContDiffOn ℝ ∞ f O) (m:ℕ) (A:gncRealSheetVanishBelow O (gncActualTimePartial f) m) :
    gncRealSheetVanishBelow O (gncActualTimePartial (fun z=>axisRead 1 z*f z)) (m+1) := by
  have E : EqOn (gncActualTimePartial (fun z=>axisRead 1 z*f z))
      ((fun z=>axisRead 1 z)*gncActualTimePartial f) O := by
    intro z hz
    exact gnc_actual_first_time_partial_of_r_factor f z
      ((F.contDiffAt (o.mem_nhds hz)).differentiableAt (by simp))
  have R : gncRealSheetVanishBelow O (fun z=>axisRead 1 z) 1 := by
    intro z hz zr k hk
    have K:k=0 := by omega
    subst k
    exact zr
  have D : ContDiffOn ℝ ∞ (gncActualTimePartial f) O :=
    gnc_actual_smooth_partial_on_open _ O o F 0
  have B := gnc_actual_real_sheet_taylor_orders_add_under_product
    (fun z=>axisRead 1 z) (gncActualTimePartial f) O o 1 m
      (axisRead 1).contDiff.contDiffOn D R A
  exact gnc_actual_real_sheet_filtration_preserved_by_open_germ _ _ O o E (m+1)
    (by simpa only [Nat.add_comm 1 m] using B)

theorem gnc_actual_original_written_P_high_time_and_radial_slots
    (f h2 h3 g22 g23 g33:SpaceTimeModel→ℝ) (O:Set SpaceTimeModel) (o:IsOpen O) (m:ℕ)
    (F:ContDiffOn ℝ ∞ f O) (H2:ContDiffOn ℝ ∞ h2 O) (H3:ContDiffOn ℝ ∞ h3 O)
    (dF:gncRealSheetVanishBelow O (gncActualTimePartial f) m)
    (dH2:gncRealSheetVanishBelow O (gncActualTimePartial h2) m)
    (dH3:gncRealSheetVanishBelow O (gncActualTimePartial h3) m)
    (d22:gncRealSheetVanishBelow O (gncActualTimePartial g22) m)
    (d23:gncRealSheetVanishBelow O (gncActualTimePartial g23) m)
    (d33:gncRealSheetVanishBelow O (gncActualTimePartial g33) m) :
    let g := gncActualRadialMetric f h2 h3 g22 g23 g33
    (∀a b:Ix4,gncRealSheetVanishBelow O (fun z=>gncActualMetricTimeVariation g z a b) m) ∧
    (∀a b:Ix4,(a=0∨a=1∨b=0∨b=1)→
      gncRealSheetVanishBelow O (fun z=>gncActualMetricTimeVariation g z a b) (m+1)) := by
  let g := gncActualRadialMetric f h2 h3 g22 g23 g33
  have V0 (A:ℝ) : gncRealSheetVanishBelow O (gncActualTimePartial (fun _=>A)) (m+1) := by
    have W : gncActualTimePartial (fun _=>A)=(fun _=>0) := by
      funext z
      simp [gncActualTimePartial,chartPartial]
    rw [W]
    exact gnc_actual_real_sheet_zero_has_every_order O (m+1)
  have Vf := gnc_actual_first_time_sheet_rank_gains_one f O o F m dF
  have Vh2 := gnc_actual_first_time_sheet_rank_gains_one h2 O o H2 m dH2
  have Vh3 := gnc_actual_first_time_sheet_rank_gains_one h3 O o H3 m dH3
  have wb (w:SpaceTimeModel→ℝ) (h:gncRealSheetVanishBelow O w (m+1)) :
      gncRealSheetVanishBelow O w m :=
    gnc_actual_real_sheet_filtration_weakens O w m (m+1) (Nat.le_succ _) h
  have E (a b:Ix4) : (fun z=>gncActualMetricTimeVariation g z a b)=
    gncActualTimePartial (fun z=>g z a b) := rfl
  dsimp only
  constructor
  · intro a b
    change gncRealSheetVanishBelow O (fun z=>gncActualMetricTimeVariation g z a b) m
    rw [E]
    fin_cases a <;> fin_cases b <;>
      first
        | exact wb _ Vf
        | exact wb _ Vh2
        | exact wb _ Vh3
        | exact wb _ (V0 0)
        | exact wb _ (V0 1)
        | exact d22
        | exact d23
        | exact d33
  · intro a b K
    change gncRealSheetVanishBelow O (fun z=>gncActualMetricTimeVariation g z a b) (m+1)
    rw [E]
    fin_cases a <;> fin_cases b <;>
      first
        | exact Vf
        | exact Vh2
        | exact Vh3
        | exact V0 0
        | exact V0 1
        | contradiction

end
end EMClassification.WedgeEdge
#print axioms EMClassification.WedgeEdge.gnc_actual_first_time_sheet_rank_gains_one
#print axioms EMClassification.WedgeEdge.gnc_actual_original_written_P_high_time_and_radial_slots