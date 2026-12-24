import GEODESIC_ACTUAL_NORMAL_COMPARISON_R3
import CHRONOLOGY_PHYSICAL_CHART_BRIDGE_R4

open Set Filter
open scoped Manifold Topology
namespace EMClassification
noncomputable section

theorem ChartCausalTrace.reverse {G : Cov2} {V : SpaceTimeModel → SpaceTimeModel}
    {U : Set SpaceTimeModel} {c : ℝ → SpaceTimeModel} {a b : ℝ}
    (hc : ChartCausalTrace G V U c a b) :
    ChartCausalTrace G (fun x => -V x) U (fun t => c (a+b-t)) a b := by
  let r := fun t : ℝ => a+b-t
  have hr : MapsTo r (Icc a b) (Icc a b) := by
    intro t ht
    unfold r
    exact ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
  have hd : Continuous r := continuous_const.sub continuous_id
  refine ⟨hc.continuous.comp hd.continuousOn hr,hc.maps.comp hr,?_⟩
  intro t ht
  have h : r t ∈ Ioo a b := ⟨by unfold r;linarith only [ht.2],by unfold r;linarith only [ht.1]⟩
  obtain ⟨u,hu,hf⟩ := hc.jet _ h
  have hd' : HasDerivAt r (-1:ℝ) t := (hasDerivAt_id t).const_sub _
  refine ⟨-u,?_,?_,?_⟩
  · have he := hu.scomp t hd'
    rw [neg_one_smul] at he
    exact he
  · simpa only [map_neg,neg_apply,neg_neg] using hf.1
  · simpa only [map_neg,neg_apply,neg_neg] using hf.2

section Physical

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    [IsManifold STModel 1 M]

theorem writtenTime_pair (g : MetricField M) (V : (x : M) → TVec x) (p : M)
    (x : SpaceTimeModel) (hx : x ∈ (extChartAt STModel p).target)
    (v : SpaceTimeModel) :
    let e := extChartAt STModel p
    chartB (coordTensor g p) x v (writtenTime V p x) =
      g (e.symm x) (mfderiv STModel STModel e.symm x v) (V (e.symm x)) := by
  let e := extChartAt STModel p
  let J : SpaceTimeModel →L[ℝ] TVec (e.symm x) := mfderiv STModel STModel e.symm x
  have hw : J (writtenTime V p x) = V (e.symm x) := writtenTime_read V p x hx
  exact (chartB_physical g p x v (writtenTime V p x)).trans (congrArg (g (e.symm x) (J v)) hw)

theorem chartCausal_iff (g : MetricField M) (V : (x : M) → TVec x) (p : M)
    (x : SpaceTimeModel) (hx : x ∈ (extChartAt STModel p).target)
    (v : SpaceTimeModel) :
    let e := extChartAt STModel p
    ChartCausal (coordTensor g p) (writtenTime V p) x v ↔
      FutureCausal g V (e.symm x) (mfderiv STModel STModel e.symm x v) := by
  unfold ChartCausal FutureCausal
  rw [chartB_physical g p x v v,writtenTime_pair g V p x hx v]

theorem chartTimelike_iff (g : MetricField M) (V : (x : M) → TVec x) (p : M)
    (x : SpaceTimeModel) (hx : x ∈ (extChartAt STModel p).target)
    (v : SpaceTimeModel) :
    let e := extChartAt STModel p
    ChartTimelike (coordTensor g p) (writtenTime V p) x v ↔
      FutureTimelike g V (e.symm x) (mfderiv STModel STModel e.symm x v) := by
  unfold ChartTimelike FutureTimelike
  rw [chartB_physical g p x v v,writtenTime_pair g V p x hx v]

theorem actualChartCausalTrace (g : MetricField M) (V : (x : M) → TVec x) (p : M)
    (U : Set SpaceTimeModel) (c : ℝ → M) (a b : ℝ)
    (hm : MapsTo c (Icc a b) ((extChartAt STModel p).source ∩
      (extChartAt STModel p) ⁻¹' U))
    (hc : ContinuousOn c (Icc a b))
    (hv : ∀ t ∈ Ioo a b,
      MDifferentiableAt RModel STModel c t ∧ FutureCausal g V (c t) (velocity c t)) :
    ChartCausalTrace (coordTensor g p) (writtenTime V p) U
      ((extChartAt STModel p) ∘ c) a b := by
  let e := extChartAt STModel p
  refine ⟨(continuousOn_extChartAt p).comp hc (fun _ ht => (hm ht).1),
    (fun _ ht => (hm ht).2),?_⟩
  intro t ht
  have hx : c t ∈ e.source := (hm (Ioo_subset_Icc_self ht)).1
  obtain ⟨hd,hf⟩ := hv t ht
  let w : SpaceTimeModel := mfderiv STModel STModel e (c t) (velocity c t)
  obtain ⟨hw,hwe⟩ := chronologyActualForwardChartJet c p t hd hx
  have inherit {x₁ x₂ : M} (he : x₁=x₂) (w₁ : TVec x₁) (w₂ : TVec x₂)
      (hh : HEq w₁ w₂) (h : FutureCausal g V x₂ w₂) : FutureCausal g V x₁ w₁ := by
    subst x₂
    cases hh
    exact h
  refine ⟨w,hw,(chartCausal_iff g V p _ (e.map_source hx) w).mpr ?_⟩
  exact inherit (e.left_inv hx) _ _ hwe hf

theorem actualNormal_timelike (g : MetricField M) (V : (x : M) → TVec x) (p : M)
    {O : Set SpaceTimeModel} (ho : O ⊆ (extChartAt STModel p).target)
    {z : SpaceTimeModel} {A : ActualChartIVP (coordTensor g p) O z}
    (B : ActualNormalBox A) (C : ChartCone (coordTensor g p) O (writtenTime V p))
    {x y : SpaceTimeModel} (hx : x ∈ Metric.ball z B.r)
    (hy : y ∈ Metric.ball z B.r)
    (h : ChartTimelike (coordTensor g p) (writtenTime V p) x (B.log x y)) :
    TimelikePiece g V ((extChartAt STModel p).symm x) ((extChartAt STModel p).symm y) := by
  let c := A.unitArc (x,B.log x y)
  let f := fun t => (c t).1
  let w := fun t => (c t).2
  have hI : Icc (0:ℝ) 1 ⊆ Icc (-1) 1 := Icc_subset_Icc (by norm_num) le_rfl
  have hc : TrueGeodesicArc (coordTensor g p) O c (Icc (-1) 1) :=
    A.unitArc_true (B.log_domain hx hy)
  have hf : ContinuousOn f (Icc (0:ℝ) 1) :=
    fun _ ht => (hc.position_jet (hI ht)).continuousAt.continuousWithinAt
  have hmap : MapsTo f (Icc (0:ℝ) 1) (extChartAt STModel p).target :=
    fun _ ht => ho (hc _ (hI ht)).1
  have htime := B.timelike_along C hx ((B.velocity_small hx hy).trans
    (half_lt_self B.δ_pos)) h.1 (s:=0) (by norm_num) (by rw [A.unitArc_zero];exact h.2)
  have hleg := actualTimelikePiece_of_inverseChart g V p f w hf hmap
    (fun _ ht => hc.position_jet (hI (Ioo_subset_Icc_self ht)))
    (fun _ ht => (chartTimelike_iff g V p _ (hmap (Ioo_subset_Icc_self ht)) _).mp
      (htime _ (Ioo_subset_Icc_self ht)))
  have hf0 : f 0 = x := by simp [f,c,A.unitArc_zero]
  have hf1 : f 1 = y := (B.geodesic_to hx hy).2.1
  rwa [hf0,hf1] at hleg

end Physical
end
end EMClassification

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    [IsManifold STModel 1 M]

/-- The weak edge in the chart can be promoted to a true timelike
piece if the starting point may move inside a prescribed neighborhood. -/
theorem actualNormal_earlier (g : MetricField M) (V : (x : M) → TVec x) (p : M)
    {O : Set SpaceTimeModel} (ho : O ⊆ (extChartAt STModel p).target)
    {z : SpaceTimeModel} {A : ActualChartIVP (coordTensor g p) O z}
    (B : ActualNormalBox A) (C : ChartCone (coordTensor g p) O (writtenTime V p))
    {c : ℝ → SpaceTimeModel} {a b : ℝ} (hab : a ≤ b)
    (hc : ChartCausalTrace (coordTensor g p) (writtenTime V p) (Metric.ball z B.r) c a b)
    {U : Set M} (hU : IsOpen U) (ha : (extChartAt STModel p).symm (c a) ∈ U) :
    ∃ x ∈ U, Chronological g V x ((extChartAt STModel p).symm (c b)) := by
  let e := extChartAt STModel p
  have hca := hc.maps (left_mem_Icc.mpr hab)
  have hcb := hc.maps (right_mem_Icc.mpr hab)
  obtain ⟨q,hq,hq0⟩ := B.earlier_centres C hca
  have ht : c a ∈ e.target := ho (B.point_mem hca)
  have hey : ContinuousAt e.symm (c a) :=
    (continuousOn_extChartAt_symm p).continuousAt ((isOpen_extChartAt_target p).mem_nhds ht)
  have hu : ∀ᶠ s in 𝓝[>] 0, e.symm (q s) ∈ U :=
    (hey.tendsto.comp hq).eventually (hU.eventually_mem ha)
  obtain ⟨s,hs,hq1,hq2⟩ := (hu.and hq0).exists
  have h := B.trace_inside C hq1 hc hq2 _ (right_mem_Icc.mpr hab)
  exact ⟨e.symm (q s),hs,Relation.TransGen.single
    (actualNormal_timelike g V p ho B C hq1 hcb h)⟩

omit [IsManifold STModel 1 M] in
theorem writtenTime_neg (V : (x : M) → TVec x) (p : M) :
    writtenTime (fun x => -V x) p = fun x => -writtenTime V p x := by
  funext x
  unfold writtenTime
  exact map_neg _ _

/-- Two-sided endpoint perturbation for actual physical weak pieces,
including nonsmooth endpoints. -/
def ActualEndpointPerturbation (g : MetricField M) (V : (x : M) → TVec x) (N : Set M) : Prop :=
  ∀ (c : ℝ → M) (a b : ℝ), a < b → MapsTo c (Icc a b) N →
    ContinuousOn c (Icc a b) →
    (∀ t ∈ Ioo a b, MDifferentiableAt RModel STModel c t ∧
      FutureCausal g V (c t) (velocity c t)) →
    (∀ U : Set M, IsOpen U → c a ∈ U → ∃ x ∈ U, Chronological g V x (c b)) ∧
    (∀ U : Set M, IsOpen U → c b ∈ U → ∃ y ∈ U, Chronological g V (c a) y)

theorem actual_local_pushup (g : MetricField M) (hg : SmoothTwoTensor g) (hL : LorentzSignature g)
    (V : (x : M) → TVec x) (hV : ContinuousDirection V)
    (ht : ∀ x, g x (V x) (V x) < 0) (p : M) :
    ∃ N : Set M, IsOpen N ∧ p ∈ N ∧ ActualEndpointPerturbation g V N := by
  let e := extChartAt STModel p
  let z := e p
  have hp : p ∈ e.source := mem_extChartAt_source p
  have ho : IsOpen e.target := isOpen_extChartAt_target p
  obtain ⟨A⟩ := actualChartIVP_exists g hg hL p e.target ho (Subset.refl _) z (e.map_source hp)
  obtain ⟨B⟩ := A.normalBox_exists
  have C : ChartCone (coordTensor g p) e.target (writtenTime V p) :=
    actualChartCone g hg hL V hV ht p (Subset.refl _)
  let N := e.source ∩ e ⁻¹' Metric.ball z B.r
  have hN : IsOpen N := (continuousOn_extChartAt p).isOpen_inter_preimage
    (isOpen_extChartAt_source p) Metric.isOpen_ball
  refine ⟨N,hN,⟨hp,Metric.mem_ball_self B.r_pos⟩,?_⟩
  intro c a b hab hm hc hv
  have hf := actualChartCausalTrace g V p _ c a b hm hc hv
  have ha : e.symm ((e ∘ c) a) = c a := e.left_inv (hm (left_mem_Icc.mpr hab.le)).1
  have hb : e.symm ((e ∘ c) b) = c b := e.left_inv (hm (right_mem_Icc.mpr hab.le)).1
  constructor
  · intro U hu h
    rw [←ha] at h
    rw [←hb]
    exact actualNormal_earlier g V p (Subset.refl _) B C hab.le hf hu h
  · intro U hu h
    let d := fun t => (e ∘ c) (a+b-t)
    have hd : ChartCausalTrace (coordTensor g p) (writtenTime (fun x => -V x) p)
        (Metric.ball z B.r) d a b := by
      rw [writtenTime_neg]
      exact hf.reverse
    have C' : ChartCone (coordTensor g p) e.target (writtenTime (fun x => -V x) p) := by
      rw [writtenTime_neg]
      exact C.reverse
    have hda : e.symm (d a) = c b := by unfold d; rw [add_sub_cancel_left];exact hb
    have hdb : e.symm (d b) = c a := by unfold d; rw [add_sub_cancel_right];exact ha
    rw [←hda] at h
    obtain ⟨y,hy,hy'⟩ := actualNormal_earlier g (fun x => -V x) p (Subset.refl _) B C'
      hab.le hd hu h
    rw [←hdb]
    exact ⟨y,hy,(actualChronological_reverse_iff g V _ _).mp hy'⟩

end EMClassification
#print axioms EMClassification.ChartCausalTrace.reverse
#print axioms EMClassification.writtenTime_pair
#print axioms EMClassification.chartCausal_iff
#print axioms EMClassification.chartTimelike_iff
#print axioms EMClassification.actualChartCausalTrace
#print axioms EMClassification.actualNormal_timelike
#print axioms EMClassification.actualNormal_earlier
#print axioms EMClassification.writtenTime_neg
#print axioms EMClassification.actual_local_pushup
