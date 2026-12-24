import C30RTod5TheOriginalInnerClockInversePriceSurvivesItsTrueScaledPhysicalCoframeR3
import C30RTod5ActualAnnularSwitchKeepsTheTrueModelTravelDirectionR2

namespace EMClassification.Tod4
open Set Filter Function Matrix Metric
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

/-- The first two physical columns at the balanced normal section:
(ρ dt,dρ) is read in (dA,dB) by (κ,−κ) and (1,1). Both actual angular
columns are unchanged. The scale itself is not changed here. -/
def c30rTod5ActualBalancedRindlerColumns (κ : ℝ) : Matrix Ix4 Ix4 ℝ :=
  fun i j=>if j=0 then (if i=0 then κ else if i=1 then -κ else 0)
    else if j=1 then (if i=0∨i=1 then 1 else 0) else (if i=j then 1 else 0)

def c30rTod5ActualBalancedRindlerInverse (κ : ℝ) : Matrix Ix4 Ix4 ℝ :=
  fun i j=>if i=0 then (if j=0 then 1/(2*κ) else if j=1 then -1/(2*κ) else 0)
    else if i=1 then (if j=0∨j=1 then 1/2 else 0) else (if i=j then 1 else 0)

theorem c30rTod5_the_balanced_real_null_axis_change_and_its_material_angles_have_their_exact_inverse
    (κ : ℝ) (κn : κ≠0) :
    c30rTod5ActualBalancedRindlerColumns κ*c30rTod5ActualBalancedRindlerInverse κ=1 ∧
    IsUnit (c30rTod5ActualBalancedRindlerColumns κ).det := by
  have W : c30rTod5ActualBalancedRindlerColumns κ*c30rTod5ActualBalancedRindlerInverse κ=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,c30rTod5ActualBalancedRindlerColumns,
        c30rTod5ActualBalancedRindlerInverse] <;> field_simp [κn] <;> ring
  refine ⟨W,isUnit_iff_ne_zero.mpr ?_⟩
  intro bad
  have D := congrArg Matrix.det W
  rw [Matrix.det_mul,bad,zero_mul,Matrix.det_one] at D
  exact zero_ne_one D

def c30rTod5ActualNondegenerateRadialScreen
    (g : Matrix Ix4 Ix4 ℝ) (m : ℝ) : Matrix Ix3 Ix3 ℝ :=
  fun i j=>if i=0 then (if j=0 then 2*m else 0) else if j=0 then 0 else g i.succ j.succ

/-- The axis metric is a literal Rindler block and the same screen. If
the physical normalization uses g(∂A,∂B)=1/2, this is exactly the unit
normal coefficient in the paper; the unrecalibrated form retains 2m.
This proof also preserves the true unaltered angular entries. -/
theorem c30rTod5_the_actual_two_null_axes_give_the_whole_unrescaled_normal_and_physical_screen_limit
    (g : Matrix Ix4 Ix4 ℝ) (κ m : ℝ)
    (symm : g.transpose=g)
    (c₀ : ∀ i,g i 0=(if i=1 then m else 0))
    (c₁ : ∀ i,g i 1=(if i=0 then m else 0)) :
    let J := c30rTod5ActualBalancedRindlerColumns κ
    J.transpose*g*J=c30rTod5ActualTimeSpatialBlock (-(2*m*κ^2)) (c30rTod5ActualNondegenerateRadialScreen g m) := by
  intro J
  have r₀ (i : Ix4) : g 0 i=(if i=1 then m else 0) :=
    (congrArg (fun n : Matrix Ix4 Ix4 ℝ=>n i 0) symm).trans (c₀ i)
  have r₁ (i : Ix4) : g 1 i=(if i=0 then m else 0) :=
    (congrArg (fun n : Matrix Ix4 Ix4 ℝ=>n i 1) symm).trans (c₁ i)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,c30rTod5ActualBalancedRindlerColumns,
      c30rTod5ActualTimeSpatialBlock,c30rTod5ActualNondegenerateRadialScreen,c₀,c₁,r₀,r₁]
  all_goals
    first
    | rfl
    | change m+m=2*m; ring
    | ring

private theorem c30rTod5_one_interval_neighborhood_works_across_the_actual_compact_angle_body
    {Y : Type*} [TopologicalSpace Y] (K : Set Y) (KC : IsCompact K)
    (r₀ : ℝ) (R : 0<r₀) (f : ℝ×Y→ℝ)
    (fc : ContinuousOn f (Icc (-r₀) r₀×ˢK)) (f₀ : ∀ y∈K,f (0,y)=0)
    (ε : ℝ) (εP : 0<ε) :
    ∃ r>0,r≤r₀ ∧ ∀ s∈Ioo (-r) r,∀ y∈K,f (s,y)<ε := by
  let K' := Icc (-r₀) r₀×ˢK
  letI : CompactSpace K' := isCompact_iff_compactSpace.mp (isCompact_Icc.prod KC)
  let F : Set K' := {q|ε≤f q.val}
  have CC : Continuous (fun q : K'=>f q.val) := continuousOn_iff_continuous_domRestrict.mp fc
  have closed : IsClosed F := isClosed_le continuous_const CC
  let S := (fun q : K'=>q.val.1) '' F
  have sc : IsCompact S := closed.isCompact.image (continuous_fst.comp continuous_subtype_val)
  have n₀ : (0:ℝ)∈Sᶜ := by
    rintro ⟨q,Q,H⟩
    have E : q.val=(0,q.val.2) := Prod.ext H rfl
    have Ky : q.val.2∈K := q.property.2
    have a : ε≤f q.val := Q
    rw [E,f₀ q.val.2 Ky] at a
    exact (not_le_of_gt εP) a
  obtain ⟨w,wP,within⟩ := Metric.mem_nhds_iff.mp (sc.isClosed.isOpen_compl.mem_nhds n₀)
  let r := min w r₀
  have rP : 0<r := lt_min wP R
  refine ⟨r,rP,min_le_right _ _,?_⟩
  intro s rs y Y
  have rr : |s|<r := abs_lt.mpr rs
  have qK : (s,y)∈K' := ⟨⟨(neg_le_neg (min_le_right w r₀)).trans rs.1.le,rs.2.le.trans (min_le_right _ _)⟩,Y⟩
  have sb : s∈Metric.ball (0:ℝ) w := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact rr.trans_le (min_le_left _ _)
  by_contra! h
  exact (within sb) ⟨⟨(s,y),qK⟩,h,rfl⟩

/-- A single true normalized null metric on the compact original marked
angular body gives its actual Rindler-limit slots uniformly. No extra
matrix approximation hypothesis is needed: joint continuity down to
the real null axes suffices for this zero-order statement. The true
one-sided rates of individual higher derivatives are separate. -/
theorem c30rTod5_the_same_original_double_normal_metric_has_a_uniform_actual_nondegenerate_model_in_its_genuine_scaled_room
    {Y : Type*} [TopologicalSpace Y] (K : Set Y) (KC : IsCompact K)
    (r₀ κ : ℝ) (R : 0<r₀) (κP : 0<κ)
    (g : ℝ×Y→Matrix Ix4 Ix4 ℝ) (ν : Y→ℝ)
    (gc : ContinuousOn g (Icc (-r₀) r₀×ˢK))
    (axes : ∀ y∈K,0<ν y∧(g (0,y)).transpose=g (0,y)∧
      (∀ i,g (0,y) i 0=(if i=1 then ν y else 0))∧(∀ i,g (0,y) i 1=(if i=0 then ν y else 0))) :
    let J := c30rTod5ActualBalancedRindlerColumns κ
    let A (y : Y) := c30rTod5ActualTimeSpatialBlock (-(2*ν y*κ^2))
      (c30rTod5ActualNondegenerateRadialScreen (g (0,y)) (ν y))
    IsUnit J.det ∧
    (∀ y∈K,J.transpose*g (0,y)*J=A y) ∧
    ∀ ε>0,∃ r>0,r≤r₀ ∧ ∀ q∈Ioo (-r) r,∀ y∈K,dist (J.transpose*g (q,y)*J) (A y)<ε := by
  intro J A
  have base (y : Y) (Yp : y∈K) : J.transpose*g (0,y)*J=A y :=
    c30rTod5_the_actual_two_null_axes_give_the_whole_unrescaled_normal_and_physical_screen_limit
      (g (0,y)) κ (ν y) (axes y Yp).2.1 (axes y Yp).2.2.1 (axes y Yp).2.2.2
  refine ⟨(c30rTod5_the_balanced_real_null_axis_change_and_its_material_angles_have_their_exact_inverse κ κP.ne').2,base,?_⟩
  intro ε ep
  let C := Icc (-r₀) r₀×ˢK
  let G := fun z : ℝ×Y=>J.transpose*g z*J
  have GC : ContinuousOn G C := (continuousOn_const.mul gc).mul continuousOn_const
  have P : MapsTo (fun z : ℝ×Y=>((0:ℝ),z.2)) C C := fun z Z=>⟨⟨neg_nonpos.mpr R.le,R.le⟩,Z.2⟩
  let X := fun z : ℝ×Y=>dist (G z) (G (0,z.2))
  have S : ContinuousOn X C := by
    unfold X
    simp only [dist_eq_norm]
    exact (GC.sub (GC.comp (continuous_const.prodMk continuous_snd).continuousOn P)).norm
  have Z : ∀ y∈K,X (0,y)=0 := fun _ _=>dist_self _
  obtain ⟨r,rp,rB,H⟩ := c30rTod5_one_interval_neighborhood_works_across_the_actual_compact_angle_body K KC r₀ R X S Z ε ep
  refine ⟨r,rp,rB,?_⟩
  intro q Q y Yp
  rw [←base y Yp]
  exact H q Q y Yp

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_balanced_real_null_axis_change_and_its_material_angles_have_their_exact_inverse
#print axioms EMClassification.Tod4.c30rTod5_the_actual_two_null_axes_give_the_whole_unrescaled_normal_and_physical_screen_limit
#print axioms EMClassification.Tod4.c30rTod5_the_same_original_double_normal_metric_has_a_uniform_actual_nondegenerate_model_in_its_genuine_scaled_room
