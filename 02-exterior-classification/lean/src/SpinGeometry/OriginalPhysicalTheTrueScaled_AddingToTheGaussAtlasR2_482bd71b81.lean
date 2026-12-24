import C30RSeatSpin.OriginalPhysicalTheActualGaussVolumeUsesTheSameInducedMetricInEveryTrueScaledEndChart
import integration_tod3.RestActualPhysicalVectorDivergenceProduction

/-! The same original height, not a fictitious rescaled height,
reads -log(r) on a true scaled cylinder. At scale exp(-s) a unit
depth slab uses the fixed radial interval [exp(-1),1]. The finite
angular windows may come from the actual end charts, rather than
the distinguished charts used to construct the Gauss book. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function MeasureTheory Topology Tod4 SpinClifford RestHarmonic
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6800000

theorem the_same_original_depth_has_its_exact_logarithmic_gradient_in_each_genuine_scaled_coordinate
    (d : SpaceModel→ℝ) (W : Set SpaceModel) (Wo : IsOpen W) (z : SpaceModel) (zW : z∈W)
    (b : ℝ) (bp : 0<b) (z₀ : 0<z 0)
    (read : EqOn d (fun y=>-Real.log (b*y 0)) W) (i : Ix3) :
    normCutSpatialPartial d z i= -(if i=0 then 1 else 0)/(z 0) := by
  let a := restActualSpatialAxisRead (0:Ix3)
  have D : HasFDerivAt (fun y : SpaceModel=>b*y 0) (b • a) z := a.hasFDerivAt.const_mul b
  have L : HasFDerivAt (fun y : SpaceModel=>-Real.log (b*y 0))
      (-((b*z 0)⁻¹ • b • a)) z := by
    have log' : HasDerivAt Real.log (b*z 0)⁻¹ (b*z 0) :=
      Real.hasDerivAt_log (mul_pos bp z₀).ne'
    have L₀ := (log'.comp_hasFDerivAt z D).neg
    exact L₀.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _=>rfl))
  have germ : d=ᶠ[𝓝 z](fun y=>-Real.log (b*y 0)) := (Wo.eventually_mem zW).mono read
  unfold normCutSpatialPartial
  rw [germ.fderiv_eq,L.fderiv]
  have C : a (endUnitAxis i)=(if i=0 then (1:ℝ) else 0) := rfl
  simp only [ContinuousLinearMap.neg_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,C]
  field_simp [bp.ne',z₀.ne'] <;> ring

theorem the_actual_logarithmic_depth_uses_only_one_bounded_radial_derivative_on_the_true_fixed_ratio_annulus
    (d : SpaceModel→ℝ) (W : Set SpaceModel) (Wo : IsOpen W) (z : SpaceModel) (zW : z∈W)
    (b a : ℝ) (bp : 0<b) (ap : 0<a) (az : a≤z 0)
    (read : EqOn d (fun y=>-Real.log (b*y 0)) W) :
    ∀ i,|normCutSpatialPartial d z i|≤a⁻¹ := by
  intro i
  have zp : 0<z 0 := ap.trans_le az
  rw [the_same_original_depth_has_its_exact_logarithmic_gradient_in_each_genuine_scaled_coordinate
    d W Wo z zW b bp zp read i]
  by_cases h : i=0
  · simp only [h,ite_true,neg_div,abs_neg,abs_of_pos (one_div_pos.mpr zp)]
    rw [←one_div a]
    exact one_div_le_one_div_of_le ap az
  · simp only [h,ite_false,neg_zero,zero_div,abs_zero]
    exact inv_nonneg.mpr ap.le

private theorem the_true_scaled_unit_slab_has_one_fixed_radial_interval
    (s d y : ℝ) (yp : 0<y) (read : d= -Real.log (Real.exp (-s)*y))
    (h : d∈Icc s (s+1)) : y∈Icc (Real.exp (-1)) 1 := by
  have ep := Real.exp_pos (-s)
  have p : Real.exp (-d)=Real.exp (-s)*y := by
    rw [read,neg_neg,Real.exp_log (mul_pos ep yp)]
  constructor
  · apply (mul_le_mul_iff_of_pos_left ep).mp
    calc
      _=Real.exp (-(s+1)) := by rw [←Real.exp_add]; congr 1 <;> ring
      _≤Real.exp (-d) := Real.exp_le_exp.mpr (neg_le_neg h.2)
      _=_ := p
  · apply (mul_le_mul_iff_of_pos_left ep).mp
    rw [←p,mul_one]
    exact Real.exp_le_exp.mpr (neg_le_neg h.1)

private theorem the_same_scaled_chart_has_the_written_first_coordinate (y : SpaceModel) :
    (restMassInnerAxialProductEquiv y).1=y 0 := by
  have h := rest_mass_actual_inner_axial_product_first
    (restMassInnerAxialProductEquiv y).1 (restMassInnerAxialProductEquiv y).2
  simpa only [Prod.mk.eta,MeasurableEquiv.symm_apply_apply] using h.symm

variable {M I : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [SecondCountableTopology M] [Fintype I]

theorem the_original_Gauss_volume_of_the_actual_unit_log_slab_is_paid_by_its_finitely_many_genuine_scaled_end_rooms
    (A : ActualSpatialMetricAtlas M) (d : M→ℝ) (S : Set M) (s : ℝ)
    (dS : ∀x∈S,d x∈Icc s (s+1))
    (e : I→OpenPartialHomeomorph M SpaceModel) (c : I→M) (h : I→SpatialCov2)
    (smooth : ∀i p x,x∈(e i).source∩(A.chart p).source →
      DifferentiableAt ℝ (A.chart p ∘ (e i).symm) (e i x))
    (hread : ∀i p x,x∈(e i).source∩(A.chart p).source →
      h i (e i x)=actualNativeSpatialMetricPull (A.metric p) (A.chart p ∘ (e i).symm) (e i x))
    (W : I→Set SpaceModel) (wm : ∀i,MeasurableSet (W i)) (wt : ∀i,W i⊆(e i).target)
    (K : I→Set (ℝ×ℝ)) (Kc : ∀i,IsCompact (K i))
    (angular : ∀ i y,y∈W i→(restMassInnerAxialProductEquiv y).2∈K i)
    (pos : ∀i y,y∈W i→0<y 0)
    (read : ∀i y,y∈W i→d ((e i).symm y)= -Real.log (Real.exp (-s)*y 0))
    (cover : ∀x∈S,∃i,x∈(e i).source ∧ e i x∈W i)
    (D : ℝ) (cap : ∀i y,y∈W i→actualHorizontalChartDensity (h i) y≤D) :
    let T : Measure (ℝ×ℝ) := (volume : Measure ℝ).prod (volume : Measure ℝ)
    let B := ∑ i,ENNReal.ofReal D*ENNReal.ofReal (1-Real.exp (-1))*T (K i)
    B≠⊤ ∧ A.volume S≤ENNReal.ofReal B.toReal := by
  intro T B
  let R := fun i=>restMassInnerAxialProductEquiv ⁻¹' (Icc (Real.exp (-1)) 1×ˢK i)
  let V := fun i=>W i∩R i
  let U := fun i=>(e i).symm '' V i
  have VM (i : I) : MeasurableSet (V i) := (wm i).inter
    ((measurableSet_Icc.prod (Kc i).isClosed.measurableSet).preimage restMassInnerAxialProductEquiv.measurable)
  have VT (i : I) : V i⊆(e i).target := inter_subset_left.trans (wt i)
  have UM (i : I) : MeasurableSet (U i) := nullArea_regular_image_borel (e i).symm (VM i) (VT i)
  have US (i : I) : U i⊆(e i).source := by
    rintro _ ⟨z,hz,rfl⟩
    exact (e i).map_target (VT i hz)
  have im (i : I) : (e i) '' (U i)=V i := by
    ext y
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      rw [(e i).right_inv (VT i hz)]
      exact hz
    · intro hy
      exact ⟨(e i).symm y,⟨y,hy,rfl⟩,(e i).right_inv (VT i hy)⟩
  have inc : S⊆⋃ i,U i := by
    intro x hx
    obtain ⟨i,xi,wi⟩ := cover x hx
    let y := e i x
    have dy := read i y wi
    rw [(e i).left_inv xi] at dy
    have rr := the_true_scaled_unit_slab_has_one_fixed_radial_interval s (d x) (y 0) (pos i y wi) dy (dS x hx)
    have yr : y∈R i := by
      refine ⟨?_,angular i y wi⟩
      rwa [the_same_scaled_chart_has_the_written_first_coordinate]
    exact mem_iUnion.mpr ⟨i,y,⟨wi,yr⟩,(e i).left_inv xi⟩
  have one (i : I) : A.volume (U i)≤ENNReal.ofReal D*ENNReal.ofReal (1-Real.exp (-1))*T (K i) := by
    have hsub : (e i) '' (U i)⊆R i := by rw [im i];exact inter_subset_right
    have hcap : ∀ y∈(e i) '' (U i),actualHorizontalChartDensity (h i) y≤D := by
      rw [im i]
      exact fun y hy=>cap i y hy.1
    have epi := the_same_physical_volume_of_a_genuine_end_window_is_bounded_by_its_own_scaled_coordinate_density
      A (e i) (c i) (h i) (smooth i) (hread i) (U i) (UM i) (US i) (R i) hsub D hcap
    unfold R at epi
    rw [rest_mass_actual_inner_product_slab_volume _ _ (K i) ((Kc i).isClosed.measurableSet),←mul_assoc] at epi
    exact epi
  have BF : B≠⊤ := ENNReal.sum_ne_top.mpr (fun i _=>
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (Kc i).measure_lt_top.ne)
  refine ⟨BF,?_⟩
  rw [ENNReal.ofReal_toReal BF]
  calc
    _≤A.volume (⋃ i,U i) := measure_mono inc
    _≤∑ i,A.volume (U i) := by simpa only [tsum_fintype] using (measure_iUnion_le (μ:=A.volume) U)
    _≤B := Finset.sum_le_sum (fun i _=>one i)

#print axioms the_same_original_depth_has_its_exact_logarithmic_gradient_in_each_genuine_scaled_coordinate
#print axioms the_actual_logarithmic_depth_uses_only_one_bounded_radial_derivative_on_the_true_fixed_ratio_annulus
#print axioms the_original_Gauss_volume_of_the_actual_unit_log_slab_is_paid_by_its_finitely_many_genuine_scaled_end_rooms
end
end EMClassification.Tod3.C30RSeatFlux
