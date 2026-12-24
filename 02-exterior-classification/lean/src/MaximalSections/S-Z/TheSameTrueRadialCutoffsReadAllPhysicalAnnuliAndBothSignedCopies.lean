import C30RTod5TheTrueOuterHarmonicCapKeepsItsOriginalRadiusDifferentialAndJoinsBothCopiesR5
import C30RTod5NativeFillingChartCocycleR2
import C30RTod5TheLiteralFillingCentersItsOriginalCoreChartsR2
import TOD4_GRAPH_ACTUAL_DOUBLE_SAME_REFLECTED_VOLUME_R4

namespace EMClassification.Tod4
open Set Filter Function
open scoped Topology ContDiff Manifold BigOperators
noncomputable section
set_option autoImplicit false

/-- One fixed profile in the original physical distance to the
selected terminal sphere. The radii are independent of the
Einstein–Maxwell deformation parameter. -/
def c30rTod5ActualRadialFillCutoff (a b x : ℝ) : ℝ :=
  Real.smoothTransition ((b-x)/(b-a))

theorem c30rTod5_actual_radial_fill_cutoff_lives_in_the_same_physical_units
    (a b : ℝ) (ab : a<b) :
    ContDiff ℝ ∞ (c30rTod5ActualRadialFillCutoff a b) ∧
      (∀ r,c30rTod5ActualRadialFillCutoff a b r∈Icc (0:ℝ) 1) ∧
      (∀ r≤a,c30rTod5ActualRadialFillCutoff a b r=1) ∧
      ∀ r≥b,c30rTod5ActualRadialFillCutoff a b r=0 := by
  let q (x : ℝ) := (b-x)/(b-a)
  have qC : ContDiff ℝ ∞ q := (contDiff_const.sub contDiff_id).div_const _
  refine ⟨Real.smoothTransition.contDiff.comp qC,fun r=>⟨Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩,?_,?_⟩
  · intro r R
    refine Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr ab)).mpr ?_)
    linarith only [R]
  · intro r R
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr R) (sub_nonneg.mpr ab.le))

/-- The actual original outer shell uses (r-R)/R, and each inner
shell uses 2(ε-r)/ε. Each expression is the same chosen profile
after using its own physical terminal distance, not replacing the
radial differential or rescaling the original comparison clock. -/
theorem c30rTod5_the_physical_original_outer_and_inner_models_use_the_literal_fixed_ratio_cutoff
    (R ε r : ℝ) (Ro : 0<R) (εo : 0<ε) :
    c30rTod5ActualRadialFillCutoff R (2*R) (3*R-r)=Real.smoothTransition ((r-R)/R) ∧
    c30rTod5ActualRadialFillCutoff (ε/4) (3*ε/4) (r-ε/4)=Real.smoothTransition (2*(ε-r)/ε) := by
  unfold c30rTod5ActualRadialFillCutoff
  constructor
  · apply congrArg Real.smoothTransition
    have u : 2*R-R=R := by ring
    rw [u]
    ring
  · apply congrArg Real.smoothTransition
    have u : 3*ε/4-ε/4=ε/2 := by ring
    rw [u]
    field_simp [εo.ne'] <;> ring

theorem c30rTod5_actual_original_cutoff_is_smooth_through_its_true_signed_seam
    (a b : ℝ) (ap : 0<a) (ab : a<b) :
    ContDiff ℝ ∞ (fun x : ℝ=>c30rTod5ActualRadialFillCutoff a b |x|) := by
  obtain ⟨c,_,plateau,_⟩ := c30rTod5_actual_radial_fill_cutoff_lives_in_the_same_physical_units a b ab
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases lt_trichotomy x 0 with h|rfl|h
  · apply (c.comp contDiff_id.neg).contDiffAt.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y Y
    exact congrArg (c30rTod5ActualRadialFillCutoff a b) (abs_of_neg Y)
  · apply (contDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) ap] with y Y
    apply plateau
    exact (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using Y : |y|<a).le
  · apply c.contDiffAt.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y Y
    exact congrArg (c30rTod5ActualRadialFillCutoff a b) (abs_of_pos Y)

variable {B E I J N : Type*} [TopologicalSpace B] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype N]
variable {d : B→ℝ}

/-- This function keeps the original angles and does not mix end
labels. Only one summand can be present. On the unchanged core all
summands vanish. At a terminal join the same physical cutoff is
used on both copies. -/
def c30rTod5ActualFiniteLabelRadialCutoff (side : N→Set B) (lo hi : N→ℝ)
    (x : ActualFillingDouble d) : ℝ := by
  classical
  exact ∑ j : N,if x.val.2∈side j then c30rTod5ActualRadialFillCutoff (lo j) (hi j) (d x.val.2) else 0

theorem c30rTod5_actual_end_cutoff_reads_the_same_radius_of_its_unique_physical_label
    (side : N→Set B) (lo hi : N→ℝ)
    (D : Pairwise (fun j k=>Disjoint (side j) (side k)))
    (x : ActualFillingDouble d) (j : N) (X : x.val.2∈side j) :
    c30rTod5ActualFiniteLabelRadialCutoff side lo hi x=
      c30rTod5ActualRadialFillCutoff (lo j) (hi j) (d x.val.2) := by
  classical
  unfold c30rTod5ActualFiniteLabelRadialCutoff
  rw [Finset.sum_eq_single j]
  · simp only [if_pos X]
  · intro k _ K
    have not : x.val.2∉side k := fun Ax=>Set.disjoint_left.mp (D K) Ax X
    simp only [if_neg not]
  · simp

theorem c30rTod5_actual_end_cutoff_has_one_value_on_both_copies_and_is_zero_off_its_actual_support
    (side : N→Set B) (lo hi : N→ℝ) (x : ActualFillingDouble d) :
    c30rTod5ActualFiniteLabelRadialCutoff side lo hi (actualFillingDoubleReflect d x)=
      c30rTod5ActualFiniteLabelRadialCutoff side lo hi x ∧
    ((∀ j,x.val.2∈side j→hi j≤d x.val.2)→
      (∀ j,lo j<hi j)→c30rTod5ActualFiniteLabelRadialCutoff side lo hi x=0) := by
  refine ⟨rfl,?_⟩
  intro H A
  classical
  unfold c30rTod5ActualFiniteLabelRadialCutoff
  apply Finset.sum_eq_zero
  intro j _
  by_cases X : x.val.2∈side j
  · rw [if_pos X]
    exact (c30rTod5_actual_radial_fill_cutoff_lives_in_the_same_physical_units _ _ (A j)).2.2.2 _ (H j X)
  · rw [if_neg X]

/-- The actual switch coefficient is smooth in every chosen
signed terminal chart, where it is the same fixed radial profile
of that chart's genuine signed read. The same proof applies at
the unrounded matching band and on the whole joined plateau. -/
theorem c30rTod5_the_actual_finite_radial_cutoff_is_smooth_on_its_real_reflected_shell_rooms
    (A : ActualFillingOriginalInteriorAndTerminalCharts d I J E) (L : (ℝ×E)≃L[ℝ]SpaceModel)
    (side : N→Set B) (lo hi : N→ℝ)
    (D : Pairwise (fun j k=>Disjoint (side j) (side k)))
    (j : J) (k : N) (low : 0<lo k) (gap : lo k<hi k)
    (W : Set (ActualFillingDouble d)) :
    let C := A.closedWrittenDoubleCover.repackNative L
    let i : ActualFillingWrittenDoubleIndex I J := .inr j
    W⊆(C.chart i).source→(∀ x∈W,x.val.2∈side k)→
    ContDiffOn ℝ ∞ (c30rTod5ActualFiniteLabelRadialCutoff side lo hi∘(C.chart i).symm) (C.chart i '' W) := by
  intro C i G P
  have p : ContDiff ℝ ∞ (fun z : SpaceModel=>c30rTod5ActualRadialFillCutoff (lo k) (hi k) |(L.symm z).1|) :=
    (c30rTod5_actual_original_cutoff_is_smooth_through_its_true_signed_seam _ _ low gap).comp
      (contDiff_fst.comp L.symm.contDiff)
  refine p.contDiffOn.congr ?_
  rintro z ⟨x,X,rfl⟩
  rw [Function.comp_apply,(C.chart i).left_inv (G X),
    c30rTod5_actual_end_cutoff_reads_the_same_radius_of_its_unique_physical_label side lo hi D x k (P x X)]
  change c30rTod5ActualRadialFillCutoff (lo k) (hi k) (d x.val.2)=
    c30rTod5ActualRadialFillCutoff (lo k) (hi k) |(L.symm (L (A.writtenDoubleChart i x))).1|
  rw [L.symm_apply_apply]
  have Dabs : |x.val.1|=d x.val.2 := actualFillingDouble_abs_coordinate d A.dnonneg x
  exact congrArg (c30rTod5ActualRadialFillCutoff (lo k) (hi k)) Dabs.symm

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_physical_original_outer_and_inner_models_use_the_literal_fixed_ratio_cutoff
#print axioms EMClassification.Tod4.c30rTod5_actual_end_cutoff_has_one_value_on_both_copies_and_is_zero_off_its_actual_support
#print axioms EMClassification.Tod4.c30rTod5_the_actual_finite_radial_cutoff_is_smooth_on_its_real_reflected_shell_rooms
