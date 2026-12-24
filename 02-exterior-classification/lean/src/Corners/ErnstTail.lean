import C30RSeat03OriginalAFCut
import integration_tod3.RestActualOriginalReceiptErnst
import TOD2_NORM_AFFALLOFF_ACTUAL_WORDS_R2

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.Tod4
open Tod3.RestHarmonic Tod3.StationaryRicci Tod3.ChartCovariance
noncomputable section

/-- Cofinality of all real-radius samplers gives one bound simultaneously over
every ray and angular point, without requiring a maximizer on a given sphere. -/
theorem c30r_original_Ernst_all_samplers_give_uniform_radial_price
    (F : SpaceModel→ℂ) (m : ℂ)
    (lim : ∀ x : ℝ→SpaceModel, (∀ᶠ r in atTop,‖x r‖=r) →
      Tendsto (fun r : ℝ=>(r:ℂ)*F (x r)) atTop (𝓝 m)) :
    ∃ R≥1, ∀ y : SpaceModel,R≤‖y‖ → ‖F y‖≤(‖m‖+1)/‖y‖ := by
  classical
  let bad := fun r : ℝ=>∃ y : SpaceModel,‖y‖=r ∧ ‖m‖+1 < r*‖F y‖
  let x : ℝ→SpaceModel := fun r => if h : bad r then Classical.choose h else r • endUnitAxis 0
  have sphere : ∀ᶠ r in atTop, ‖x r‖=r := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    by_cases h : bad r
    · simpa only [x,dif_pos h] using (Classical.choose_spec h).1
    · simp [x,h,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,norm_original_end_axis_unit]
  have near := (lim x sphere).norm.eventually (Iio_mem_nhds (lt_add_one ‖m‖))
  obtain ⟨a,ha⟩ := eventually_atTop.mp (near.and (eventually_ge_atTop (0:ℝ)))
  refine ⟨max a 1,le_max_right _ _,?_⟩
  intro y hy
  let r := ‖y‖
  have r0 : 0<r := zero_lt_one.trans_le ((le_max_right a 1).trans hy)
  apply (le_div_iff₀ r0).mpr
  rw [mul_comm]
  by_contra! too
  have b : bad r := ⟨y,rfl,too⟩
  have Y : ‖m‖+1<r*‖F (x r)‖ := by simpa only [x,dif_pos b] using (Classical.choose_spec b).2
  have t := (ha r ((le_max_left a 1).trans hy)).1
  change ‖(r:ℂ)*F (x r)‖<‖m‖+1 at t
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos r0] at t
  exact (lt_asymm Y t)

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def c30rOriginalPhysicalU (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ)
    (D : RestActualOriginalPhysicalEndReceipt H τ) (x : SpaceModel) : ℂ :=
  (1-D.A.toPhysicalChart.ernst
    (restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart)
    (restTimeWrittenSlice τ x))/2

theorem c30r_same_original_ADM_Ernst_U_has_uniform_inverse_radius_price
    (H : ClassificationInput (M:=M) (S:=S)) (τ : ℝ) (D : RestActualOriginalPhysicalEndReceipt H τ) :
    ∃ R≥1, ∃ K≥0, ∀ x : SpaceModel,R≤‖x‖ → ‖c30rOriginalPhysicalU H τ D x‖≤K/‖x‖ := by
  let F := fun x=>D.A.toPhysicalChart.ernst
    (restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart)
    (restTimeWrittenSlice τ x)-1
  let m : ℂ := -(D.critical.coefficient (.inl (0,0)):ℂ)
  obtain ⟨R,hR,c⟩ := c30r_original_Ernst_all_samplers_give_uniform_radial_price F m
    (fun x hx=>(rest_mass_actual_original_receipt_same_Ernst_and_Maxwell_monopoles H τ D x hx).1)
  refine ⟨R,hR,(‖m‖+1)/2,by positivity,?_⟩
  intro x hx
  have e : c30rOriginalPhysicalU H τ D x = -(F x)/2 := by unfold c30rOriginalPhysicalU F;ring
  rw [e,norm_div,norm_neg]
  norm_num
  have bound := div_le_div_of_nonneg_right (c x hx) (by norm_num : (0:ℝ)≤2)
  exact bound.trans_eq (by ring)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30r_same_original_ADM_Ernst_U_has_uniform_inverse_radius_price
