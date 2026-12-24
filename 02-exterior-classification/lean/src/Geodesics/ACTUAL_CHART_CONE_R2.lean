import GEODESIC_ACTUAL_NORMAL_GAUSS_R2
import DOC_ACTUAL_NULL_ENERGY_CORE_R2

open Set Filter
open scoped Manifold Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

def ChartCausal (G : Cov2) (V : SpaceTimeModel → SpaceTimeModel)
    (x v : SpaceTimeModel) : Prop :=
  chartB G x v v ≤ 0 ∧ chartB G x v (V x) < 0

def ChartTimelike (G : Cov2) (V : SpaceTimeModel → SpaceTimeModel)
    (x v : SpaceTimeModel) : Prop :=
  chartB G x v v < 0 ∧ chartB G x v (V x) < 0

/-- Exactly the chart facts used below; all provided by the spacetime
hypotheses in actualChartCone. -/
structure ChartCone (G : Cov2) (O : Set SpaceTimeModel)
    (V : SpaceTimeModel → SpaceTimeModel) : Prop where
  metric : RegularWrittenMetric G O
  spray : RegularSpray G O
  continuous : ContinuousOn V O
  time : ∀ x ∈ O, chartB G x (V x) (V x) < 0
  perp : ∀ x ∈ O, ∀ k v : SpaceTimeModel, k ≠ 0 → chartB G x k k ≤ 0 →
    chartB G x k v = 0 → 0 ≤ chartB G x v v

section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    [IsManifold STModel 1 M]

def writtenTime (V : (x : M) → TVec x) (p : M) (x : SpaceTimeModel) : SpaceTimeModel :=
  let e := extChartAt STModel p
  mfderiv STModel STModel e (e.symm x) (V (e.symm x))

theorem writtenTime_read (V : (x : M) → TVec x) (p : M)
    (x : SpaceTimeModel) (hx : x ∈ (extChartAt STModel p).target) :
    let e := extChartAt STModel p
    mfderiv STModel STModel e.symm x (writtenTime V p x) = V (e.symm x) :=
  physicalTangent_chart_right_inverse p x hx _

theorem actualChartCone (g : MetricField M) (hg : SmoothTwoTensor g) (hL : LorentzSignature g)
    (V : (x : M) → TVec x) (hV : ContinuousDirection V)
    (ht : ∀ x, g x (V x) (V x) < 0) (p : M)
    {O : Set SpaceTimeModel} (ho : O ⊆ (extChartAt STModel p).target) :
    ChartCone (coordTensor g p) O (writtenTime V p) := by
  let e := extChartAt STModel p
  refine ⟨actualRegularWrittenMetric g hg hL p ho,actualWritten_regularSpray g hg hL p ho,
    (hV p).mono ho,?_,?_⟩
  · intro x hx
    have he := physicalPairing_inverse_chart g p x (ho hx) (V (e.symm x)) (V (e.symm x))
    exact lt_of_eq_of_lt ((chartB_physical g p x _ _).trans he) (ht _)
  · intro x hx k v hne hkk hkv
    let J : SpaceTimeModel →L[ℝ] TVec (e.symm x) := mfderiv STModel STModel e.symm x
    have hinj : Function.Injective J :=
      (actualWrittenInverseDerivative_bijective p x (ho hx)).1
    have hk : J k ≠ 0 := fun h => hne (hinj (h.trans J.map_zero.symm))
    rw [chartB_physical] at hkk hkv ⊢
    exact actualLorentz_causalPerp_nonnegative g hL (e.symm x) (J k) (J v) hk hkk hkv

end

variable {G : Cov2} {O : Set SpaceTimeModel} {V : SpaceTimeModel → SpaceTimeModel}
    {x k v : SpaceTimeModel}

theorem ChartCausal.nonzero (hk : ChartCausal G V x k) : k ≠ 0 := by
  intro h
  have ht := hk.2
  rw [h,map_zero,zero_apply] at ht
  exact (lt_irrefl _ ht)

theorem ChartCone.pair_ne_zero (C : ChartCone G O V) (hx : x ∈ O)
    (hk : k ≠ 0) (hkk : chartB G x k k ≤ 0) (hvv : chartB G x v v < 0) :
    chartB G x k v ≠ 0 :=
  fun h => (not_le_of_gt hvv) (C.perp x hx k v hk hkk h)

/-- A future causal direction pairs strictly negatively with every
future timelike direction. The contradiction vector is a positive
combination of the two timelike vectors orthogonal to k. -/
theorem ChartCone.future_pair (C : ChartCone G O V) (hx : x ∈ O)
    (hk : ChartCausal G V x k) (hv : ChartTimelike G V x v) :
    chartB G x k v < 0 := by
  let B := chartB G x
  by_contra! h
  have hpos : 0 < B k v := lt_of_le_of_ne h
    (C.pair_ne_zero hx hk.nonzero hk.1 hv.1).symm
  let a := -B k (V x)
  let b := B k v
  have ha : 0 < a := neg_pos.mpr hk.2
  have hb : 0 < b := hpos
  let u := a • v + b • V x
  have hku : B k u = 0 := by
    unfold u
    rw [map_add,map_smul,map_smul]
    simp only [smul_eq_mul,a,b]
    ring
  have hvu : B v u < 0 := by
    unfold u
    rw [map_add,map_smul,map_smul]
    exact add_neg (mul_neg_of_pos_of_neg ha hv.1) (mul_neg_of_pos_of_neg hb hv.2)
  have htu : B (V x) u < 0 := by
    unfold u
    rw [map_add,map_smul,map_smul]
    have htv : B (V x) v < 0 := lt_of_eq_of_lt ((C.metric x hx).2.2 _ _) hv.2
    exact add_neg (mul_neg_of_pos_of_neg ha htv) (mul_neg_of_pos_of_neg hb (C.time x hx))
  have huu : B u u < 0 := by
    let L := B.flip u
    change L (a • v + b • V x) < 0
    rw [map_add,map_smul,map_smul]
    exact add_neg (mul_neg_of_pos_of_neg ha hvu) (mul_neg_of_pos_of_neg hb htu)
  exact (not_le_of_gt huu) (C.perp x hx k u hk.nonzero hk.1 hku)

theorem ChartCone.reverse (C : ChartCone G O V) : ChartCone G O (fun x => -V x) :=
  ⟨C.metric,C.spray,C.continuous.neg,fun x hx => by
    simpa only [map_neg,neg_apply,neg_neg] using C.time x hx,C.perp⟩

end
end EMClassification
#print axioms EMClassification.writtenTime_read
#print axioms EMClassification.actualChartCone
#print axioms EMClassification.ChartCausal.nonzero
#print axioms EMClassification.ChartCone.pair_ne_zero
#print axioms EMClassification.ChartCone.future_pair
#print axioms EMClassification.ChartCone.reverse
