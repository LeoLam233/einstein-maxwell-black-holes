import integration_tod3.SpinActualPhysicalSignedLocalLift
import integration_tod3.SpinActualPhysicalTransitionChain
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! The finite rotations needed by the pullback projection are produced
by the original oriented spatial atlas, with genuine physical chart
ownership. Weights come from the distance to the complement of each
actual pulled-back chart; no whole singular simplex must fit in a
single physical chart. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 PairedGeometry RestHarmonic
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

variable {X M : Type*} [PseudoMetricSpace X] [CompactSpace X] [TopologicalSpace M]

private def roomDepth (U : Set X) (x : X) : ℝ := by
  classical
  exact if Uᶜ.Nonempty then Metric.infDist x Uᶜ else 1

omit [CompactSpace X] in
private theorem roomDepth_cont (U : Set X) : Continuous (roomDepth U) := by
  classical
  by_cases h : Uᶜ.Nonempty
  · rw [show roomDepth U=(fun x=>Metric.infDist x Uᶜ) by funext x; simp [roomDepth,h]]
    exact Metric.continuous_infDist_pt (Uᶜ : Set X)
  · rw [show roomDepth U=(fun _=>(1:ℝ)) by funext x; simp [roomDepth,h]]
    exact continuous_const

omit [CompactSpace X] in
private theorem roomDepth_nonneg (U : Set X) (x : X) : 0≤roomDepth U x := by
  classical
  by_cases h : Uᶜ.Nonempty
  · simpa only [roomDepth,h,ite_true] using (Metric.infDist_nonneg (x:=x) (s:=Uᶜ))
  · simp [roomDepth,h]

omit [CompactSpace X] in
private theorem roomDepth_pos (U : Set X) (oU : IsOpen U) (x : X) :
    0<roomDepth U x ↔ x∈U := by
  classical
  by_cases h : Uᶜ.Nonempty
  · rw [roomDepth,ite_eq_left h,←oU.isClosed_compl.notMem_iff_infDist_pos h]
    simp
  · simp only [roomDepth,h,ite_false,zero_lt_one,true_iff]
    by_contra hn
    exact h ⟨x,hn⟩

theorem the_actual_compact_parameter_has_a_finite_original_chart_partition_with_exact_positive_ownership
    (A : ActualSpatialMetricAtlas M) (f : C(X,M)) :
    ∃ (J : Finset M) (w : J→C(X,ℝ)),
      (∀ x i,0≤w i x) ∧ (∀ x,∑ i,w i x^2=1) ∧
      ∀ x i,w i x≠0 ↔ f x∈(A.chart i.val).source := by
  classical
  let U (p : M) : Set X := f ⁻¹' (A.chart p).source
  have Uo (p : M) : IsOpen (U p) := (A.chart p).open_source.preimage f.continuous
  have cover : (Set.univ : Set X)⊆⋃p,U p := fun x _=>mem_iUnion.mpr ⟨f x,A.memSource (f x)⟩
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover U Uo cover
  let t (i : J) (x : X) := roomDepth (U i.val) x
  let sum (x : X) := ∑ i : J,t i x
  have sum_cont : Continuous sum := continuous_finsetSum _ (fun i _=>roomDepth_cont (U i.val))
  have sum_pos (x : X) : 0<sum x := by
    have H := hJ (Set.mem_univ x)
    simp only [Set.mem_iUnion] at H
    obtain ⟨j,hj,hxj⟩ := H
    have hpos : 0<t ⟨j,hj⟩ x := (roomDepth_pos _ (Uo j) x).mpr hxj
    have low : t ⟨j,hj⟩ x≤sum x :=
      Finset.single_le_sum (f:=fun i : J=>t i x) (fun i _=>roomDepth_nonneg (U i.val) x) (Finset.mem_univ _)
    exact hpos.trans_le low
  let w : J→C(X,ℝ) := fun i=>⟨fun x=>Real.sqrt (t i x/sum x),
    Real.continuous_sqrt.comp ((roomDepth_cont (U i.val)).div sum_cont (fun x=>(sum_pos x).ne'))⟩
  refine ⟨J,w,fun x i=>Real.sqrt_nonneg _,?_,?_⟩
  · intro x
    change (∑ i : J,(Real.sqrt (t i x/sum x))^2)=1
    rw [show (∑ i : J,(Real.sqrt (t i x/sum x))^2)=(∑ i : J,t i x/sum x) from
      Finset.sum_congr rfl (fun i _=>Real.sq_sqrt (div_nonneg (roomDepth_nonneg _ _) (sum_pos x).le))]
    rw [←Finset.sum_div]
    exact div_self (sum_pos x).ne'
  · intro x i
    change Real.sqrt (t i x/sum x)≠0 ↔ x∈U i.val
    have pr : 0≤Real.sqrt (t i x/sum x) := Real.sqrt_nonneg _
    have ee : Real.sqrt (t i x/sum x)≠0 ↔ 0<Real.sqrt (t i x/sum x) :=
      ⟨fun h=>lt_of_le_of_ne pr (Ne.symm h),ne_of_gt⟩
    rw [ee,Real.sqrt_pos,div_pos_iff_of_pos_right (sum_pos x)]
    exact roomDepth_pos (U i.val) (Uo i.val) x

namespace ActualSpatialMetricAtlas

variable (A : ActualSpatialMetricAtlas M) (o : RestActualSpatialClosedOrientedTwo A)
variable (unit : ∀ p x,x∈(A.chart p).target → o.sign p x*o.sign p x=1)
variable (sym : ∀ p x,x∈(A.chart p).target→∀ i j,A.metric p x i j=A.metric p x j i)
variable (pos : ∀ p x,x∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p x) v)

variable {p q l x : M}

include unit sym pos in
theorem signed_spin_rotation_has_actual_three_chart_composition
    (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) (hl : x∈(A.chart l).source) :
    A.signedSpinRotation o q l (A.chart q x)*A.signedSpinRotation o p q (A.chart p x)=
      A.signedSpinRotation o p l (A.chart p x) := by
  let F (p : M) := actualPhysicalOrientedSpinCoframe (o.sign p (A.chart p x)) (A.metric p (A.chart p x))
  let N (p : M) := actualPhysicalOrientedSpinFrame (o.sign p (A.chart p x)) (A.metric p (A.chart p x))
  let R (p q : M) := A.signedSpinRotation o p q (A.chart p x)
  let L (p q : M) := actualSpatialJacobian (A.transition p q) (A.chart p x)
  have data (p q : M) (ph : x∈(A.chart p).source) (qh : x∈(A.chart q).source) :
      F q*L p q=R p q*F p := by
    have pp := (A.chart p).map_source ph
    have qq := (A.chart q).map_source qh
    have H := (A.signed_rotation_reads_true_overlap o ph qh (unit _ _ pp) (unit _ _ qq)
      (sym _ _ pp) (sym _ _ qq) (pos _ _ pp) (pos _ _ qq)).2.2
    change F q*L p q=(F q*L p q*N p)*F p at H
    have time : A.transition p q (A.chart p x)=A.chart q x := A.transition_reads ph
    have r : R p q=F q*L p q*N p := by simp only [R,ActualSpatialMetricAtlas.signedSpinRotation,time,F,L,N]
    rwa [←r] at H
  have compare : L p l=L q l*L p q := A.transition_derivative_actual_triple hp hq hl
  have prices (t : M) (ht : x∈(A.chart t).source) : F t*N t=1 :=
    (actual_same_metric_oriented_frame_pair _ (unit _ _ ((A.chart t).map_source ht)) _
      (sym _ _ ((A.chart t).map_source ht)) (pos _ _ ((A.chart t).map_source ht))).1
  have row : (R q l*R p q)*F p=R p l*F p := by
    rw [Matrix.mul_assoc,←data p q hp hq,←Matrix.mul_assoc,←data q l hq hl,Matrix.mul_assoc,←compare,data p l hp hl]
  have row' := congrArg (fun Z : SpinRealMatrix=>Z*N p) row
  change ((R q l*R p q)*F p)*N p=(R p l*F p)*N p at row'
  simp only [Matrix.mul_assoc,prices p hp,Matrix.mul_one] at row'
  exact row'

include unit sym pos in
theorem signed_spin_rotation_is_actual_unit_and_reverse_on_the_same_physical_overlap
    (hp : x∈(A.chart p).source) (hq : x∈(A.chart q).source) :
    let R := A.signedSpinRotation o p q (A.chart p x)
    R.transpose*R=1 ∧ R.det=1 ∧
      R.transpose=A.signedSpinRotation o q p (A.chart q x) := by
  let R (p q : M) := A.signedSpinRotation o p q (A.chart p x)
  have so (p q : M) (ph : x∈(A.chart p).source) (qh : x∈(A.chart q).source) :
      (R p q).transpose*(R p q)=1 ∧ (R p q).det=1 := by
    have pp := (A.chart p).map_source ph
    have qq := (A.chart q).map_source qh
    have h := (A.signed_rotation_reads_true_overlap o ph qh (unit _ _ pp) (unit _ _ qq)
      (sym _ _ pp) (sym _ _ qq) (pos _ _ pp) (pos _ _ qq))
    have e : (A.transition p q (A.chart p x))=A.chart q x := A.transition_reads ph
    simpa only [R,ActualSpatialMetricAtlas.signedSpinRotation,e] using And.intro h.1 h.2.1
  have self_mul :
      R q q*R q q=R q q := A.signed_spin_rotation_has_actual_three_chart_composition o unit sym pos hq hq hq
  have self_eq : R q q=1 := by
    calc
      R q q=((R q q).transpose*R q q)*R q q := by rw [(so q q hq hq).1,Matrix.one_mul]
      _=(R q q).transpose*(R q q*R q q) := Matrix.mul_assoc _ _ _
      _=1 := by rw [self_mul,(so q q hq hq).1]
  have prod : R p q*R q p=1 :=
    (A.signed_spin_rotation_has_actual_three_chart_composition o unit sym pos hq hp hq).trans self_eq
  refine ⟨(so p q hp hq).1,(so p q hp hq).2,?_⟩
  change (R p q).transpose=R q p
  calc
    (R p q).transpose=(R p q).transpose*(R p q*R q p) := by rw [prod,Matrix.mul_one]
    _=((R p q).transpose*R p q)*R q p := (Matrix.mul_assoc _ _ _).symm
    _=R q p := by rw [(so p q hp hq).1,Matrix.one_mul]

private theorem continuous_quaternion_rotation : Continuous nativeSpinQMatrix := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;>
    simp only [nativeSpinQMatrix,nativeSpinQRotate,dot,cross3,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,
      smul_eq_mul] <;> fun_prop

include unit sym pos in
theorem signed_spin_rotation_continuous_on_its_actual_pair_of_spatial_chart_sources
    (diff : ∀ p q,ContDiffOn ℝ ∞ (A.transition p q)
      ((A.chart p).target∩(A.chart p).symm ⁻¹' (A.chart q).source))
    (p q : M) :
    ContinuousOn (fun y=>A.signedSpinRotation o p q (A.chart p y))
      ((A.chart p).source∩(A.chart q).source) := by
  intro x hx
  let y := A.chart p x
  have ty : y∈(A.chart p).target := (A.chart p).map_source hx.1
  have qsrc : (A.chart p).symm y∈(A.chart q).source := by
    dsimp [y]
    rw [(A.chart p).left_inv hx.1]
    exact hx.2
  obtain ⟨L,l₀,l₁,hg⟩ := A.actual_local_signed_spin_lift o unit sym pos diff p q y ty qsrc
  have lc : ContinuousAt L y := l₀.continuousAt.prodMk (continuousAt_pi.mpr (fun j=>(l₁ j).continuousAt))
  have c : ContinuousAt (fun z=>nativeSpinQMatrix (L z)) y :=
    continuous_quaternion_rotation.continuousAt.comp lc
  have straight : ContinuousAt (A.signedSpinRotation o p q) y := c.congr_of_eventuallyEq (hg.mono (fun z hz=>hz.2.1.symm))
  have chartc := (A.chart p).continuousOn.continuousAt ((A.chart p).open_source.mem_nhds hx.1)
  exact (straight.comp chartc).continuousWithinAt

end ActualSpatialMetricAtlas

#print axioms the_actual_compact_parameter_has_a_finite_original_chart_partition_with_exact_positive_ownership
#print axioms ActualSpatialMetricAtlas.signed_spin_rotation_is_actual_unit_and_reverse_on_the_same_physical_overlap
#print axioms ActualSpatialMetricAtlas.signed_spin_rotation_continuous_on_its_actual_pair_of_spatial_chart_sources
end
end EMClassification.Tod3.SpinClifford
