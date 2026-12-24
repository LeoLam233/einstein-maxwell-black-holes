import TOD6_OTHER_END_ACTUAL_UNIT_NORMAL_LARGE_CARTESIAN_COMPONENT
import TOD6_OTHER_END_ACTUAL_ARBITRARY_MARKING_NO_FINITE_ESCAPE_R2
open Set Filter Function
open scoped Topology Manifold BigOperators
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- No ordinary distant sheet's true spatial unit normal can have
all three original constant coordinate pairings small. The pairings
here use h on the actual marked initial cut, with exactly the
coefficient matrix appearing in the prescribed AF input. -/
theorem ClassificationInput.other_end_actual_far_unit_normal_not_three_small_physical_pairings
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion) :
    ∃ R ≥ E.R₀, ∀ x : SpaceModel, R < ‖x‖ → ∀ v : SpaceModel,
      H.g (E.ι x) (mfderiv CutModel STModel E.ι x v)
        (mfderiv CutModel STModel E.ι x v) = 1 →
      ∃ i : Ix3, (1/6:ℝ) < |∑ j : Ix3, endH H.g E.ι x i j * v j| := by
  classical
  obtain ⟨a,ha,hLarge⟩ := H.other_end_actual_far_physical_unit_normal_has_large_cartesian_component E
  obtain ⟨b,hb,hFloor⟩ := H.other_end_arbitrary_metricFloor E
  obtain ⟨c,hc,hAF⟩ := E.af.common_zeroth_radius (δ:=1/36) (by norm_num)
  let R := max a (max b c)
  refine ⟨R,ha.trans (le_max_left _ _),?_⟩
  intro x hx v hv
  obtain ⟨i,hi⟩ := hLarge x ((le_max_left _ _).trans_lt hx) v hv
  have hFloor' := hFloor x (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx) v
  rw [hv] at hFloor'
  have hV : ‖v‖ ≤ 2 := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < ‖v‖+2 by positivity)]
  let δ : Ix3 → ℝ := fun j => if i=j then 1 else 0
  have hδ : (∑ j, δ j * v j) = v i := by
    rw [Finset.sum_eq_single i]
    · simp [δ]
    · intro j _ h
      simp [δ,Ne.symm h]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  have hEntry (j : Ix3) : |(endH H.g E.ι x i j-δ j) * v j| ≤ (1/18:ℝ) := by
    have hCoeff := (hAF x (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hx) i j).1
    have hvj₀ : |v j| ≤ ‖v‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j
    have hvj : |v j| ≤ 2 := hvj₀.trans hV
    rw [abs_mul]
    exact (mul_le_mul hCoeff hvj (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hDev : |(∑ j, endH H.g E.ι x i j * v j)-v i| ≤ (1/6:ℝ) := by
    rw [←hδ,←Finset.sum_sub_distrib]
    simp_rw [←sub_mul]
    calc
      _ ≤ ∑ j : Ix3, |(endH H.g E.ι x i j-δ j) * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Ix3, (1/18:ℝ) := Finset.sum_le_sum fun j _ => hEntry j
      _ = _ := by norm_num
  refine ⟨i,?_⟩
  have hTri := abs_add_le ((∑ j, endH H.g E.ι x i j * v j)-v i) (-(∑ j, endH H.g E.ι x i j * v j))
  rw [show (∑ j, endH H.g E.ι x i j * v j)-v i+
    -(∑ j, endH H.g E.ι x i j * v j) = -v i by ring,abs_neg,abs_neg] at hTri
  linarith only [hTri,hDev,hi]

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_far_unit_normal_not_three_small_physical_pairings

