import C30RSeatEndsEveryConnectedComponentOfTheActualAngularMetricHasFiniteIntrinsicDistancesAndTheGenuineStationaryActionActsThereByDistanceIsometries
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open Set Function Filter Manifold MeasureTheory Bundle
open scoped Manifold Bundle Topology ContDiff ENNReal NNReal
namespace EMClassification.C30RSeatEnds
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {Y:Type*}[NormedAddCommGroup Y][NormedSpace ℝ Y]
variable {C:Type*}[TopologicalSpace C][ChartedSpace Y C][IsManifold 𝓘(ℝ,Y) ∞ C]
local notation "AngularModel" => 𝓘(ℝ,Y)

/-- The speed bound is for the true Riemannian length, not the arbitrary
ambient chart topology.  Integrating on the interval between the actual
transverse parameters gives a TWO-POINT estimate, not just a bound from
the center. -/
theorem the_straight_transverse_curve_in_the_same_real_angular_chart_is_uniformly_lipschitz_in_true_path_distance_for_all_pairs_in_a_small_open_interval
    (g:ContinuousRiemannianMetric Y (TangentSpace AngularModel : C→Type _))(p:C)(w:Y):
    letI :RiemannianBundle (TangentSpace AngularModel : C→Type _):=⟨g.toRiemannianMetric⟩;
    let c := chartAt Y p;
    let L := fun t : ℝ => c p + t • w;
    let f := c.symm ∘ L;
    ∃ (a : ℝ), 0 < a ∧ ∃ (K : NNReal),
      (∀ (t : ℝ), (t ∈ Set.Ioo (-a) a) → L t ∈ c.target ∧ ContMDiffAt 𝓘(ℝ,ℝ) AngularModel ∞ f t) ∧
      (∀ (x y : ℝ), (x ∈ Set.Ioo (-a) a) → (y ∈ Set.Ioo (-a) a) →
        riemannianEDist AngularModel (f x) (f y) ≤ (K : ENNReal) * edist x y):=by
  classical
  letI :RiemannianBundle (TangentSpace AngularModel : C→Type _):=⟨g.toRiemannianMetric⟩
  intro c L f
  obtain ⟨K,_,dt⟩:=eventually_enorm_mfderivWithin_symm_extChartAt_lt AngularModel p
  have localBound:∀ᶠ u:Y in 𝓝 (c p),‖mfderiv AngularModel AngularModel c.symm u‖ₑ<(K:ℝ≥0∞):=by
    have k : ((extChartAt AngularModel p).symm : Y → C) = c.symm := rfl
    have j : extChartAt AngularModel p p = c p := rfl
    have e : ∀ᶠ u:Y in 𝓝 (c p),
        ‖mfderiv AngularModel AngularModel ((extChartAt AngularModel p).symm:Y→C) u‖ₑ < (K:ℝ≥0∞) := by
      simpa only [ModelWithCorners.range_eq_univ,nhdsWithin_univ,mfderivWithin_univ,j] using dt
    exact (congrArg (fun h:Y→C => ∀ᶠ u:Y in 𝓝 (c p), ‖mfderiv AngularModel AngularModel h u‖ₑ < (K:ℝ≥0∞)) k).mp e
  have line(t:ℝ):HasDerivAt L w t:=by
    change HasDerivAt (fun s:ℝ=>c p+s • w) w t
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const w).const_add (c p))
  have ls:ContDiff ℝ ∞ L:=contDiff_const.add (contDiff_id.smul contDiff_const)
  have zero:L 0=c p:=by simp [L]
  have nc:Tendsto L (𝓝 0) (𝓝 (c p)):=zero ▸ ls.continuous.tendsto 0
  have center:c p∈c.target:=c.map_source (mem_chart_source Y p)
  have inC : ∀ᶠ u:Y in 𝓝 (c p),u∈c.target := c.open_target.mem_nhds center
  have around := nc.eventually (inC.and localBound)
  obtain ⟨a,apos,small⟩:=Metric.mem_nhds_iff.mp around
  have shift(t:ℝ)(ht:t∈Ioo (-a) a):L t∈c.target ∧ ‖mfderiv AngularModel AngularModel c.symm (L t)‖ₑ<(K:ℝ≥0∞):=by
    apply small
    simpa [Metric.mem_ball,Real.dist_eq,abs_lt] using ht
  have bs(t:ℝ)(ht:t∈Ioo (-a) a):ContMDiffAt AngularModel AngularModel ∞ c.symm (L t):=(contMDiffOn_chart_symm (I:=AngularModel) (x:=p)).contMDiffAt (c.open_target.mem_nhds (shift t ht).1)
  have fs(t:ℝ)(ht:t∈Ioo (-a) a):ContMDiffAt 𝓘(ℝ,ℝ) AngularModel ∞ f t:=(bs t ht).comp t (contMDiffAt_iff_contDiffAt.mpr ls.contDiffAt)
  have speed(t:ℝ)(ht:t∈Ioo (-a) a):‖mfderiv 𝓘(ℝ,ℝ) AngularModel f t 1‖ₑ≤((K*‖w‖₊:ℝ≥0):ℝ≥0∞):=by
    have d:mfderiv 𝓘(ℝ,ℝ) AngularModel L t 1=w:=by rw [mfderiv_eq_fderiv];exact (line t).deriv
    change ‖mfderiv 𝓘(ℝ,ℝ) AngularModel ((c.symm:Y→C) ∘ L) t 1‖ₑ≤_
    rw [mfderiv_comp t ((bs t ht).mdifferentiableAt (by simp)) ((show ContMDiffAt 𝓘(ℝ,ℝ) AngularModel ∞ L t from contMDiffAt_iff_contDiffAt.mpr ls.contDiffAt).mdifferentiableAt (by simp))]
    change ‖mfderiv AngularModel AngularModel c.symm (L t) (mfderiv 𝓘(ℝ,ℝ) AngularModel L t 1)‖ₑ ≤ _
    rw [d, ENNReal.coe_mul]
    let D : Y →L[ℝ] TangentSpace AngularModel (c.symm (L t)) := mfderiv AngularModel AngularModel c.symm (L t)
    apply (ContinuousLinearMap.le_opENorm D w).trans
    gcongr
    exact (shift t ht).2.le
    exact (enorm_eq_nnnorm w).le
  let Z:=K*‖w‖₊
  have ordered(x y:ℝ)(hx:x∈Ioo (-a) a)(hy:y∈Ioo (-a) a)(xy:x≤y):
      riemannianEDist AngularModel (f x) (f y)≤(Z:ℝ≥0∞)*edist x y:=by
    have sub:Icc x y⊆Ioo (-a) a:=fun z hz=>⟨hx.1.trans_le hz.1,hz.2.trans_lt hy.2⟩
    have ss:ContMDiffOn 𝓘(ℝ,ℝ) AngularModel 1 f (Icc x y):=fun t ht=>((fs t (sub ht)).of_le (by simp)).contMDiffWithinAt
    calc
      riemannianEDist AngularModel (f x) (f y)≤pathELength AngularModel f x y:=riemannianEDist_le_pathELength ss rfl rfl xy
      _≤∫⁻ _ in Ioo x y,(Z:ℝ≥0∞):=by
        rw [pathELength_eq_lintegral_mfderiv_Ioo]
        exact setLIntegral_mono' measurableSet_Ioo (fun t ht=>speed t (sub ⟨ht.1.le,ht.2.le⟩))
      _=(Z:ℝ≥0∞)*edist x y:=by rw [setLIntegral_const,Real.volume_Ioo,edist_dist,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr xy),neg_sub]
  refine ⟨a,apos,Z,fun t ht=>⟨(shift t ht).1,fs t ht⟩,?_⟩
  intro x y hx hy
  rcases le_total x y with xy|yx
  · exact ordered x y hx hy xy
  · simpa only [riemannianEDist_comm (x:=f y) (y:=f x),edist_comm y x] using ordered y x hy hx yx
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_straight_transverse_curve_in_the_same_real_angular_chart_is_uniformly_lipschitz_in_true_path_distance_for_all_pairs_in_a_small_open_interval
