import GEODESIC_ACTUAL_PATH_OPERATORS_R4
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Contracting
import GEODESIC_ACTUAL_CHART_CONNECTION
import GEODESIC_ACTUAL_CONNECTION_COMPATIBILITY

open MeasureTheory Set Filter Function
open scoped Topology NNReal
namespace EMClassification
noncomputable section

namespace ParallelIVP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Time := Icc (0:ℝ) 1

def clamp (s : ℝ) : Time := ⟨max 0 (min 1 s),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem clamp_continuous : Continuous clamp := by
  apply Continuous.subtype_mk
  change Continuous fun s : ℝ => max 0 (min 1 s)
  fun_prop

theorem clamp_eq (s : Time) : clamp s.val = s := by
  apply Subtype.ext
  exact (max_eq_right ((le_min zero_le_one s.property.1))).trans (min_eq_right s.property.2)

def weighted (A : C(Time,E →L[ℝ] E)) (K : ℝ) (f : C(Time,E)) (t : ℝ) :=
  Real.exp (K*t) • A (clamp t) (f (clamp t))

theorem weighted_continuous (A : C(Time,E →L[ℝ] E)) (K : ℝ) (f : C(Time,E)) :
    Continuous (weighted A K f) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
    ((A.continuous.comp clamp_continuous).clm_apply (f.continuous.comp clamp_continuous))

theorem weighted_bound (A : C(Time,E →L[ℝ] E)) (K : ℝ) (hK : 2*‖A‖ ≤ K)
    (f : C(Time,E)) (s : ℝ) :
    ‖weighted A K f s‖ ≤ (Real.exp (K*s) * K) * (‖f‖/2) := by
  rw [weighted,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  have h := ((A (clamp s)).le_opNorm (f (clamp s))).trans
    (mul_le_mul (A.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
  calc
    _ ≤ Real.exp (K*s) * (‖A‖ * ‖f‖) := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ ≤ Real.exp (K*s) * (K/2 * ‖f‖) := by gcongr;linarith
    _ = _ := by ring

theorem weighted_integral_bound (A : C(Time,E →L[ℝ] E)) (K : ℝ) (hK : 2*‖A‖ ≤ K)
    (f : C(Time,E)) (t : Time) :
    ‖∫ s in 0..t.val, weighted A K f s‖ ≤ Real.exp (K*t.val) * (‖f‖/2) := by
  let B := fun s : ℝ => Real.exp (K*s) * (‖f‖/2)
  let b := fun s : ℝ => (Real.exp (K*s) * K) * (‖f‖/2)
  have hc : Continuous b := by unfold b;fun_prop
  have hd (s : ℝ) : HasDerivAt B (b s) s := by
    simpa only [mul_one,B,b] using (((hasDerivAt_id' s).const_mul K).exp.mul_const (‖f‖/2))
  have hint : IntervalIntegrable b volume (0:ℝ) t.val := hc.intervalIntegrable 0 t.val
  have h := intervalIntegral.norm_integral_le_of_norm_le (f:=weighted A K f) t.property.1
    (Filter.Eventually.of_forall fun s _ => weighted_bound A K hK f s) hint
  have he : (∫ s in 0..t.val, b s) = B t.val - B 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hint
  exact h.trans (he.le.trans (sub_le_self _ (by unfold B;positivity)))

end ParallelIVP
end
end EMClassification

open MeasureTheory Set Filter Function
open scoped Topology NNReal
namespace EMClassification
noncomputable section

namespace ParallelIVP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def primitive (A : C(Time,E →L[ℝ] E)) (K : ℝ) (f : C(Time,E)) (t : ℝ) : E :=
  ∫ s in 0..t, weighted A K f s

theorem primitive_derivative (A : C(Time,E →L[ℝ] E)) (K : ℝ) (f : C(Time,E)) (t : ℝ) :
    HasDerivAt (primitive A K f) (weighted A K f t) t := by
  have hc := weighted_continuous A K f
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.continuousOn.stronglyMeasurableAtFilter isOpen_univ t (by simp)) hc.continuousAt

def picard (A : C(Time,E →L[ℝ] E)) (K : ℝ) (v : E) (f : C(Time,E)) : C(Time,E) where
  toFun t := Real.exp (-(K*t.val)) • (v + primitive A K f t.val)
  continuous_toFun := by
    have h : Continuous (primitive A K f) :=
      continuous_iff_continuousAt.mpr fun t => (primitive_derivative A K f t).continuousAt
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val).neg).smul
      (continuous_const.add (h.comp continuous_subtype_val))

omit [CompleteSpace E] in
theorem primitive_sub (A : C(Time,E →L[ℝ] E)) (K : ℝ) (f g : C(Time,E)) (t : ℝ) :
    primitive A K f t - primitive A K g t = primitive A K (f-g) t := by
  have he : weighted A K (f-g) = fun s => weighted A K f s - weighted A K g s := by
    funext s
    simp only [weighted,ContinuousMap.sub_apply,map_sub,smul_sub]
  unfold primitive
  rw [he,intervalIntegral.integral_sub ((weighted_continuous A K f).intervalIntegrable 0 t)
    ((weighted_continuous A K g).intervalIntegrable 0 t)]

theorem picard_contraction (A : C(Time,E →L[ℝ] E)) (K : ℝ) (hK : 2*‖A‖ ≤ K) (v : E) :
    ContractingWith (1/2 : ℝ≥0) (picard A K v) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro f g
  rw [dist_eq_norm,dist_eq_norm]
  norm_num
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖Real.exp (-(K*t.val)) • (v + primitive A K f t.val) -
    Real.exp (-(K*t.val)) • (v + primitive A K g t.val)‖ ≤ _
  rw [← smul_sub,add_sub_add_left_eq_sub,primitive_sub,norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left (weighted_integral_bound A K hK (f-g) t)
    (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero]
  exact le_of_eq (by ring)

theorem solve (A : C(Time,E →L[ℝ] E)) (v : E) :
    ∃ u : ℝ → E, u 0 = v ∧ ∀ t : Time, HasDerivAt u (A t (u t.val)) t.val := by
  let K := 2 * ‖A‖
  have H := picard_contraction A K le_rfl v
  let f := H.fixedPoint (picard A K v)
  let u := fun t => v + primitive A K f t
  have hzero : u 0 = v := by simp [u,primitive]
  refine ⟨u,hzero,?_⟩
  intro t
  have hf : f t = Real.exp (-(K*t.val)) • u t.val :=
    (congrArg (fun g : C(Time,E) => g t) H.fixedPoint_isFixedPt).symm
  have he : weighted A K f t.val = A t (u t.val) := by
    rw [weighted,clamp_eq,hf,map_smul,smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]
  have h := (primitive_derivative A K f t.val).const_add v
  rw [he] at h
  exact h

end ParallelIVP

theorem actual_linear_transport_exists
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : ℝ → E →L[ℝ] E} (hA : ContinuousOn A (Icc (0:ℝ) 1)) (v : E) :
    ∃ u : ℝ → E, u 0 = v ∧ ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt u (A t (u t)) t := by
  let B : C(ParallelIVP.Time,E →L[ℝ] E) := ⟨(Icc (0:ℝ) 1).domRestrict A,
    continuousOn_iff_continuous_domRestrict.mp hA⟩
  obtain ⟨u,h0,hu⟩ := ParallelIVP.solve B v
  exact ⟨u,h0,fun t ht => hu ⟨t,ht⟩⟩

end
end EMClassification

open Set Function Filter
open scoped Manifold Topology ContDiff
namespace EMClassification
noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M] [IsManifold STModel 1 M]

private theorem connection_factor {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set SpaceTimeModel} {f : SpaceTimeModel → ℝ} (h : ContDiffOn ℝ ∞ f s)
    (a : F) : ContDiffOn ℝ ∞ (fun x => f x • a) s :=
  h.smul contDiffOn_const

private theorem connection_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Set SpaceTimeModel) (T : Finset Ix4)
    (f : Ix4 → SpaceTimeModel → F) (h : ∀ i ∈ T, ContDiffOn ℝ ∞ (f i) s) :
    ContDiffOn ℝ ∞ (fun x => ∑ i ∈ T, f i x) s := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (contDiffOn_const (c := (0 : F)))
  | @insert a J ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem actualChartGamma_smooth (g : MetricField M) (hg : SmoothTwoTensor g)
    (hL : LorentzSignature g) (p : M) :
    ContDiffOn ℝ ∞ (chartGamma (coordTensor g p)) (extChartAt STModel p).target := by
  unfold chartGamma
  apply connection_sum
  intro a _
  apply connection_sum
  intro i _
  apply connection_sum
  intro j _
  exact connection_factor (actualWrittenChristoffel_contDiffOn g hg hL p a i j) _

omit [IsManifold STModel 1 M] in
theorem actualChartB_smooth (g : MetricField M) (hg : SmoothTwoTensor g) (p : M) :
    ContDiffOn ℝ ∞ (chartB (coordTensor g p)) (extChartAt STModel p).target := by
  unfold chartB
  apply connection_sum
  intro i _
  apply connection_sum
  intro j _
  exact connection_factor (actualWrittenMetric_coefficient_contDiffOn g hg p i j) _

end
end EMClassification

open Set Function Filter
open scoped Manifold Topology ContDiff
namespace EMClassification
noncomputable section

def CovDerivAt (G : Cov2) (c : ℝ → GeodesicState) (Y : ℝ → SpaceTimeModel)
    (U : SpaceTimeModel) (t : ℝ) : Prop :=
  HasDerivAt Y (U - chartGamma G (c t).1 (c t).2 (Y t)) t

def ParallelAlong (G : Cov2) (c : ℝ → GeodesicState) (Y : ℝ → SpaceTimeModel) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, CovDerivAt G c Y 0 t

variable {G : Cov2} {O : Set SpaceTimeModel} {c : ℝ → GeodesicState}
    {Y Z : ℝ → SpaceTimeModel} {U V : SpaceTimeModel} {t : ℝ}

theorem TrueGeodesicArc.velocity_parallel (hc : TrueGeodesicArc G O c (Icc 0 1)) :
    ParallelAlong G c (fun r => (c r).2) := by
  intro t ht
  unfold CovDerivAt
  rw [zero_sub,← chartGamma_geodesic]
  exact hc.velocity_jet ht

theorem TrueGeodesicArc.cov_pairing (hc : TrueGeodesicArc G O c (Icc 0 1))
    (hg : RegularWrittenMetric G O) (hs : ∀ x i j, G x i j = G x j i)
    (ht : t ∈ Icc (0:ℝ) 1) (hY : CovDerivAt G c Y U t) (hZ : CovDerivAt G c Z V t) :
    HasDerivAt (fun r => chartB G (c r).1 (Y r) (Z r))
      (chartB G (c t).1 U (Z t) + chartB G (c t).1 (Y t) V) t := by
  obtain ⟨hjet,hd,hb⟩ := hg _ (hc t ht).1
  have h := chartB_along G _ _ _ hjet (hc.position_jet ht) hY hZ
  rw [chartGamma_compatible hd hs hb,map_sub,sub_apply,map_sub] at h
  convert h using 1
  ring

theorem TrueGeodesicArc.parallel_pairing (hc : TrueGeodesicArc G O c (Icc 0 1))
    (hg : RegularWrittenMetric G O) (hs : ∀ x i j, G x i j = G x j i)
    (hY : ParallelAlong G c Y) (hZ : ParallelAlong G c Z) (ht : t ∈ Icc (0:ℝ) 1) :
    chartB G (c t).1 (Y t) (Z t) = chartB G (c 0).1 (Y 0) (Z 0) := by
  rcases ht.1.eq_or_lt with h|h
  · rw [←h]
  let F := fun r => chartB G (c r).1 (Y r) (Z r)
  have hF (s : ℝ) (h' : s ∈ Icc (0:ℝ) t) : HasDerivAt F 0 s := by
    have hs' : s ∈ Icc (0:ℝ) 1 := ⟨h'.1, h'.2.trans ht.2⟩
    have hj := hc.cov_pairing hg hs hs' (hY _ hs') (hZ _ hs')
    simpa only [map_zero,zero_apply,add_zero] using hj
  obtain ⟨s,hs',he⟩ := exists_deriv_eq_slope F h
    (fun s hi => (hF s hi).continuousAt.continuousWithinAt)
    (fun s hi => (hF s (Ioo_subset_Icc_self hi)).differentiableAt.differentiableWithinAt)
  rw [(hF s (Ioo_subset_Icc_self hs')).deriv,sub_zero] at he
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right h.ne')

theorem TrueGeodesicArc.parallel_exists (hc : TrueGeodesicArc G O c (Icc 0 1))
    (hg : ContinuousOn (chartGamma G) O) (v : SpaceTimeModel) :
    ∃ Y : ℝ → SpaceTimeModel, Y 0 = v ∧ ParallelAlong G c Y := by
  have hm : MapsTo (fun t => (c t).1) (Icc (0:ℝ) 1) O := fun _ ht => (hc _ ht).1
  have hp : ContinuousOn (fun t => (c t).1) (Icc (0:ℝ) 1) :=
    fun _ ht => (hc.position_jet ht).continuousAt.continuousWithinAt
  have hv : ContinuousOn (fun t => (c t).2) (Icc (0:ℝ) 1) :=
    fun _ ht => (hc.velocity_jet ht).continuousAt.continuousWithinAt
  let A := fun t => -(chartGamma G (c t).1 (c t).2)
  have hA : ContinuousOn A (Icc (0:ℝ) 1) := ((hg.comp hp hm).clm_apply hv).neg
  obtain ⟨Y,h0,hY⟩ := actual_linear_transport_exists hA v
  exact ⟨Y,h0,fun t ht => by simpa only [CovDerivAt,zero_sub,A,neg_apply] using hY t ht⟩

end
end EMClassification
#print axioms EMClassification.ParallelIVP.clamp_continuous
#print axioms EMClassification.ParallelIVP.clamp_eq
#print axioms EMClassification.ParallelIVP.weighted_continuous
#print axioms EMClassification.ParallelIVP.weighted_bound
#print axioms EMClassification.ParallelIVP.weighted_integral_bound
#print axioms EMClassification.ParallelIVP.primitive_derivative
#print axioms EMClassification.ParallelIVP.primitive_sub
#print axioms EMClassification.ParallelIVP.picard_contraction
#print axioms EMClassification.ParallelIVP.solve
#print axioms EMClassification.actual_linear_transport_exists
#print axioms EMClassification.actualChartGamma_smooth
#print axioms EMClassification.actualChartB_smooth
#print axioms EMClassification.TrueGeodesicArc.velocity_parallel
#print axioms EMClassification.TrueGeodesicArc.cov_pairing
#print axioms EMClassification.TrueGeodesicArc.parallel_pairing
#print axioms EMClassification.TrueGeodesicArc.parallel_exists
