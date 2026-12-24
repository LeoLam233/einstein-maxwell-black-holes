import C30RTod5TheSameActualOldHarmonicCovariantTensorPaysEveryCartesianWordAfterItsOwnCenteredPhysicalDilationR2

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap Metric C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.StationaryRicci Tod3.RestHarmonic
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "V" => SpaceModel
local notation "Mat" => Matrix Ix4 Ix4 ℝ

def c30rTod5ActualOldHarmonicFarSlotError
    {M S:Type*}[TopologicalSpace M][TopologicalSpace S][ChartedSpace SpaceTimeModel M][ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
    (H:ClassificationInput (M:=M) (S:=S))(τ:ℝ)(D:RestActualOriginalPhysicalEndReceipt H τ)(q x:V):Mat:=
  D.A.toPhysicalChart.metric (restTimeWrittenSlice τ (actualGraphOuterDilation q (‖q‖/128) x))-originalRestFlatMetric

/-- One original harmonic exterior threshold produces one
common genuine scaled budget for all sixteen physical coefficients
and every actual first and second spatial derivative. No radius
is chosen after choosing the metric component or derivative. -/
theorem c30rTod5_the_same_true_ADM_receipt_pays_one_joint_Ctwo_metric_error_before_any_logarithmic_or_graph_rechart
    {M S:Type*}[TopologicalSpace M][TopologicalSpace S][ChartedSpace SpaceTimeModel M][ChartedSpace SpaceModel S]
    [IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
    (H:ClassificationInput (M:=M) (S:=S))(τ:ℝ)(D:RestActualOriginalPhysicalEndReceipt H τ):
    let K:=ball (0:V) 64
    ∃ρ≥1,∃A≥0,∀q:V,ρ<‖q‖→
      let B:=c30rTod5ActualOldHarmonicFarSlotError H τ D q
      (∀x∈K,max D.productRadius D.cutRadius<‖actualGraphOuterDilation q (‖q‖/128) x‖) ∧
      (∀i j:Ix4,ContDiffOn ℝ ∞ (fun x=>B x i j) K) ∧
      ∀x∈K,∀i j:Ix4,
        let f:=fun x:V=>B x i j
        |f x|≤A/‖q‖ ∧
        (∀k:Ix3,|graphDir (endUnitAxis k) f x|≤A/‖q‖) ∧
        ∀k l:Ix3,|graphDir (endUnitAxis l) (graphDir (endUnitAxis k) f) x|≤A/‖q‖:=by
  classical
  intro K
  let J:=Unit ⊕ (Ix3 ⊕ (Ix3×Ix3))
  let word:J→List Ix3
    | .inl _ => []
    | .inr (.inl k)=>[k]
    | .inr (.inr (k,l))=>[l,k]
  let Idx:=Ix4×Ix4×J
  let R:=max D.productRadius D.cutRadius
  let O:=restActualExteriorOpen R
  let f(i j:Ix4)(x:V):ℝ:=D.A.toPhysicalChart.metric (restTimeWrittenSlice τ x) i j-originalRestFlatMetric i j
  have rates(k:Idx):∃r≥1,∃A≥0,∀q:V,r<‖q‖→∀x∈K,
      R<‖actualGraphOuterDilation q (‖q‖/128) x‖ ∧
      |restTrueCartesianIterated (word k.2.2) ((f k.1 k.2.1)∘actualGraphOuterDilation q (‖q‖/128)) x|≤A/‖q‖:=
    c30rTod5_the_identical_old_ADM_harmonic_covariant_metric_has_a_linear_error_in_every_true_word_of_its_actual_centered_dilation
      H τ D k.1 k.2.1 (word k.2.2)
  choose r r₁ A A₀ P using rates
  let ρ:=1+∑k:Idx,r k
  let C:=∑k:Idx,A k
  have r0(k:Idx):0≤r k:=zero_le_one.trans (r₁ k)
  refine ⟨ρ,le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>r0 i)),C,
    Finset.sum_nonneg (fun i _=>A₀ i),?_⟩
  intro q Q B
  have rp(k:Idx):r k<‖q‖:=by
    apply lt_of_le_of_lt _ Q
    exact (Finset.single_le_sum (fun j _=>r0 j) (Finset.mem_univ k)).trans (by dsimp [ρ];linarith)
  have X(x:V)(X:x∈K):R<‖actualGraphOuterDilation q (‖q‖/128) x‖:=
    (P ((0:Ix4),(0:Ix4),.inl ()) q (rp _) x X).1
  have map:MapsTo (actualGraphOuterDilation q (‖q‖/128)) K O:=fun x xK=>X x xK
  have F (i j:Ix4):ContDiffOn ℝ ∞ (f i j) O:=by
    let d:AFPhysicalHarmonicSlots:=some (Sum.inl (i,j))
    let s:=physicalHarmonicEndFieldBook H τ D
    have p:=the_actual_harmonic_receipt_produces_the_full_smooth_metric_and_Ernst_word_prices_and_the_faster_actual_mixed_row_on_one_and_the_same_uncut_exterior H τ D
    have eq:(fun x:V=>s x d)=f i j:=by
      funext x
      have v:=congrArg (fun A:Mat=>A i j) (p.2.2.2.1 x)
      change originalRestFlatMetric i j+s x d=D.A.toPhysicalChart.metric (restTimeWrittenSlice τ x) i j at v
      change s x d=D.A.toPhysicalChart.metric (restTimeWrittenSlice τ x) i j-originalRestFlatMetric i j
      linarith only [v]
    exact eq ▸ contDiffOn_pi.mp p.1 d
  have Bs(i j:Ix4):ContDiffOn ℝ ∞ (fun x=>B x i j) K:=
    (F i j).comp (contDiff_const.add (contDiff_id.const_smul (‖q‖/128))).contDiffOn map
  have CO(k:Idx):A k≤C:=Finset.single_le_sum (fun d _=>A₀ d) (Finset.mem_univ k)
  have BW(x:V)(X:x∈K)(k:Idx):
      |restTrueCartesianIterated (word k.2.2) (fun y=>B y k.1 k.2.1) x|≤C/‖q‖:=by
    change |restTrueCartesianIterated (word k.2.2) ((f k.1 k.2.1)∘actualGraphOuterDilation q (‖q‖/128)) x|≤_
    exact ((P k q (rp k) x X).2).trans (div_le_div_of_nonneg_right (CO k) (norm_nonneg _))
  refine ⟨X,Bs,?_⟩
  intro x xK i j g
  exact ⟨BW x xK (i,j,.inl ()),fun k=>BW x xK (i,j,.inr (.inl k)),fun k l=>BW x xK (i,j,.inr (.inr (k,l)))⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_true_ADM_receipt_pays_one_joint_Ctwo_metric_error_before_any_logarithmic_or_graph_rechart
