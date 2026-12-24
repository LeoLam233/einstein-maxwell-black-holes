import C30RTod5HorizontalSevenTrueAtomsR4
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ADM_REGISTERED_GLOBAL_STRICT
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_LOCAL_HOLDER_PHYSICAL_ATOMS_ROW_R3

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace MeasureTheory Matrix Metric ContinuousLinearMap
open Tod3.SpinClifford Tod3.SpinWeak Tod3.ChartCovariance Tod3.SwitchedFlux
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section

variable {B ι : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B] [T2Space B] [CompactSpace B] [IsManifold CutModel ∞ B] [Fintype ι]

set_option synthInstance.maxHeartbeats 350000 in
set_option maxHeartbeats 0 in
/-- The same compact physical filling can carry the whole
horizontal stationary metric family. Each D[t].metric already
is the actual written metric with its original mixed slots;
zero in D[t].metricAt 0 means merely that no additional ADM
shear is introduced. On this family the normalized Banach
operator is strictly differentiable and exactly the true
unprojected physical stationary graph equation. -/
theorem actualFilling_the_real_horizontal_family_has_its_own_strict_local_Banach_equation_without_a_polynomial_metric_parameter
    (A : ActualSpatialMetricAtlas B) [IsFiniteMeasure A.volume]
    (D : ℝ→ActualFillingNativeADMAtlas A)
    (T : ActualFillingHolderAtlas B ι) (α : ℝ) (α₀ : 0<α) (α₁ : α≤1) (x₀ : B)
    (hq : ∀ i,ContMDiffOn CutModel 𝓘(ℝ,SpaceModel) ∞ (T.chart i) (T.chart i).source)
    (he : ∀ p,ContMDiffOn 𝓘(ℝ,SpaceModel) CutModel ∞ (A.chart p).symm (A.chart p).target)
    (q : ι→B) (Tq : ∀ i,T.chart i=A.chart (q i))
    (dense : ∀ i,T.core i⊆closure (interior (T.core i)))
    (compact : ∀ i,IsCompact (T.core i : Set SpaceModel))
    (convex : ∀ i,Convex ℝ (T.core i : Set SpaceModel))
    (nonempty : ∀ i,(T.core i : Set SpaceModel).Nonempty)
    (diam : ∀ i,∀ x∈T.core i,∀ y∈T.core i,‖x-y‖≤1)
    (ρ : ∀ i,actualGraphHolderSubmodule (T.core i) α)
    (ρR : ∀ i (y : T.core i),(ρ i).val.1 y=(actualHorizontalChartDensity (A.metric (q i)) y.val)⁻¹)
    (z : ℝ×ActualFillingNormalizedHolderDomain T α x₀)
    (r : ℝ) (r₀ : 0<r) (O : ι→Set (ℝ×SpaceModel))
    (Oo : ∀ i,IsOpen (O i))
    (near : ∀ i,Icc (z.1-r) (z.1+r)×ˢT.core i⊆O i)
    (joint : ∀ i a b,ContDiffOn ℝ ∞ (fun w : ℝ×SpaceModel=>
      (D w.1).metricAt 0 (q i) (actualFillingNativeADMRead (q i) w.2) a b) (O i))
    (negative : ∀ i w,w∈O i→
      ((D w.1).metricAt 0 (q i) (actualFillingNativeADMRead (q i) w.2)).det<0)
    (Z : (D z.1).pressureAdmissible 0 z.2.val.1) :
    let X := ActualFillingNormalizedHolderDomain T α x₀
    let Y := ActualFillingNormalizedHolderRange T α (actualFillingHolderSamePhysicalMean A.volume)
    ∃ (F : ℝ×X→Y) (L : ℝ×X→L[ℝ]Y) (S : ℝ×X→ActualFillingC2RegisteredGraphData A),
      HasStrictFDerivAt F L z ∧
      ∀ᶠ v in 𝓝 z,((F v).val.1:B→ℝ)=(S v).residual ∧
        (D v.1).pressureAdmissible 0 v.2.val.1 ∧ (S v).G=(D v.1).metricAt 0 ∧
        (S v).read=actualFillingNativeADMRead ∧
        (S v).slope=actualFillingNativeGraphSlope A v.2.val.1 := by
  classical
  intro X Y
  let E := ℝ×X
  let J := Icc (z.1-r) (z.1+r)
  let G (v : E) := (D v.1).metricAt 0
  let P (v : E) := actualFillingNativeGraphSlope A v.2.val.1
  let w := actualFillingNativeADMRead (B:=B)
  let good (v : E) := (D v.1).pressureAdmissible 0 v.2.val.1
  have zJ : z.1∈J := ⟨by linarith only [r₀],by linarith only [r₀]⟩
  have tails : ∀ᶠ v : E in 𝓝 z,v.1∈J :=
    continuous_fst.continuousAt.tendsto.eventually
      (Icc_mem_nhds (sub_lt_self _ r₀) (lt_add_of_pos_right _ r₀))
  choose a aS aR using (fun i=>actualFilling_the_same_horizontal_joint_stationary_coefficients_and_own_height_supply_the_true_strict_Holder_atoms
    A T i (q i) (Tq i) α α₀ α₁ x₀ (compact i) (convex i) (diam i)
    (fun t=>(D t).metricAt 0 (q i)) (O i) (Oo i) z r r₀ (near i) (joint i) (negative i))
  let pressurePoly (i : ι) (v : E) : actualGraphHolderSubmodule (T.core i) α :=
    (actualFillingPhysicalPressurePoly (X:=T.core i) α).eval α (fun j=>a i j v)
  have ct (v : E) (p : B) :
      ContDiffOn ℝ 2 ((v.2.val.1:B→ℝ)∘(A.chart p).symm) (A.chart p).target :=
    actualFilling_written_scalar_C2_on_same_chart (A.chart p) (he p) (v.2.val.1:B→ℝ)
      (actualFilling_holder_carrier_is_same_physical_C2_height T α α₀ hq x₀ v.2)
  have wR (p : B) (y : SpaceModel) (_ : y∈(A.chart p).target) :
      (actualAxisRepack (w p y)).2=y := by
    unfold w actualFillingNativeADMRead
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have pp (v : E) (V : v.1∈J) (i : ι) (x : T.core i) :
      (pressurePoly i v).val.1 x=
        stationaryGraphPressure (G v (q i)) (P v (q i)) (w (q i) x.val) := by
    let p := q i
    let U := (A.chart p).target
    let m := fun y=>G v p (w p y)
    have cp : T.core i⊆U := by
      intro y Y
      have c := T.core_in_target i Y
      rwa [Tq i] at c
    have neg (y : SpaceModel) (Y : y∈U) : (m y).det<0 :=
      (actualFilling_native_ADM_metric_same_negative_and_symmetric (D v.1) 0 p y Y).1
    have sm (a b : Ix4) : ContDiffOn ℝ ∞ (fun y=>m y a b) U := by
      have C := actualFilling_ADM_shear_reads_smooth_stationary_field
        ⟨U,(A.chart p).open_target⟩ ((D v.1).metric p) ((D v.1).shift p)
        ((D v.1).smoothMetric p) ((D v.1).smoothShift p) 0 a b
      exact C.congr (fun y _=>congrArg (fun m : Matrix Ix4 Ix4 ℝ=>m a b)
        (actualFilling_native_ADM_metric_reads_same_spatial_slot (D v.1) 0 p y))
    have hS := actualFilling_native_graph_slope_C1_from_same_C2_height A v.2.val.1 w wR (ct v) p
    have cP : ContinuousOn (fun y=>stationaryGraphPressure (G v p) (P v p) (w p y)) U := by
      intro y Y
      have T := (A.chart p).open_target.mem_nhds Y
      have Ia (a b : Ix4) : DifferentiableAt ℝ (fun y=>(m y)⁻¹ a b) y := by
        have R : ContDiffAt ℝ ∞ (fun x=>(m x)⁻¹ a b) y :=
          (actualMatrix_inverse_coefficient_contDiffOn U m sm (fun x X=>(neg x X).ne) a b).contDiffAt T
        exact R.differentiableAt (by simp)
      have Ra : DifferentiableAt ℝ (fun x=>Real.sqrt (-(m x).det)) y := by
        have R : ContDiffAt ℝ ∞ (fun x=>Real.sqrt (-(m x).det)) y :=
          (((actualMatrix_det_contDiffOn U m sm).neg).sqrt (fun x X=>(Ne.symm (neg_pos.mpr (neg x X)).ne))).contDiffAt T
        exact R.differentiableAt (by simp)
      have Pa (a : Ix3) : DifferentiableAt ℝ (fun y=>P v p (w p y) a) y :=
        ((hS a).contDiffAt T).differentiableAt (by simp)
      exact (actualFilling_physical_pressure_and_numerator_differentiable_on_same_chart (X':=SpaceModel)
        α (G v p) (P v p) (w p) y Ia Ra Pa (fun _=>0)).1.continuousAt.continuousWithinAt
    refine actualFilling_continuous_Holder_core_reads_dense_interior (T.core i) α (dense i) (pressurePoly i v)
      (fun y=>stationaryGraphPressure (G v p) (P v p) (w p y)) (cP.mono cp) ?_ x
    intro y Y
    let b := actualFillingWrittenGraphAtom (G v p) (P v p) (w p)
    let C := fun (u : actualGraphHolderSubmodule (T.core i) α) (_ : SpaceModel)=>u.val.1 y
    have R := (actualFillingPhysicalPressurePoly (X:=T.core i) α).chartRead_matches_HolderEval α
      (fun j=>a i j v) b C y y.val (fun j=>(aR i v V y Y j).symm) (fun _=>rfl)
    rw [actualFillingPhysicalPressurePoly_same_original_value] at R
    exact R.symm
  have cell (i : ι) : ∀ᶠ v in 𝓝 z,∀ x : T.core i,0<(pressurePoly i v).val.1 x := by
    let _ : CompactSpace (T.core i) := isCompact_iff_compactSpace.mp (compact i)
    obtain ⟨w,wK⟩ := nonempty i
    let _ : Nonempty (T.core i) := ⟨⟨w,wK⟩⟩
    have zpos (x : T.core i) : 0<(pressurePoly i z).val.1 x := by
      have Q := T.core_in_target i x.property
      rw [Tq i] at Q
      rw [pp z zJ]
      exact Z (q i) x.val Q
    obtain ⟨_,DpressurePoly⟩ :=
      actualFillingPhysicalPressurePoly_strict_for_same_Holder_atoms (X:=T.core i) (E:=E) α (a i) z (aS i)
    exact actualFilling_same_compact_Holder_positive_open_of_continuous α (pressurePoly i) z DpressurePoly.continuousAt zpos
  have success : ∀ᶠ v : E in 𝓝 z,good v := by
    filter_upwards [tails,Filter.eventually_all.mpr cell] with v V Pos
    apply actualFilling_global_pressure_positive_from_same_finite_cover A T q Tq (G v) w (P v)
      (fun p y Y=>(actualFilling_native_ADM_metric_same_negative_and_symmetric (D v.1) 0 p y Y).1)
      (fun p y Y=>(actualFilling_native_ADM_metric_same_negative_and_symmetric (D v.1) 0 p y Y).2)
      ((D v.1).same_metric_overlap 0)
      (actualFilling_native_graph_slope_same_C2_chart_covector A v.2.val.1 w wR (ct v))
    intro i y Y
    exact (pp v V i ⟨y,interior_subset Y⟩) ▸ Pos i ⟨y,interior_subset Y⟩
  let S (v : E) : ActualFillingC2RegisteredGraphData A :=
    if V : good v then (D v.1).registerSameHeight 0 v.2.val.1 (ct v) V else
      (D z.1).registerSameHeight 0 z.2.val.1 (ct z) Z
  have sr : ∀ᶠ v in 𝓝 z,(S v).G=G v ∧ (S v).read=w ∧ (S v).slope=P v := by
    filter_upwards [success] with v V
    rw [show S v=(D v.1).registerSameHeight 0 v.2.val.1 (ct v) V by
      simp only [S,dif_pos V]]
    exact ⟨rfl,rfl,rfl⟩
  have patches (i : ι) :
      ∃ Q : E→actualGraphHolderSubmodule (T.core i) α,
        ActualFillingHasStrictHolderDerivative α z Q ∧
        ∀ᶠ v in 𝓝 z,∀ x : T.core i,x.val∈interior (T.core i)→
          (Q v).val.1 x=(S v).residual ((T.chart i).symm x.val) := by
    let _ : CompactSpace (T.core i) := isCompact_iff_compactSpace.mp (compact i)
    obtain ⟨y,yK⟩ := nonempty i
    let _ : Nonempty (T.core i) := ⟨⟨y,yK⟩⟩
    let W : Set (T.core i) := {x|x.val∈interior (T.core i)}
    have cp (x : T.core i) : x.val∈(A.chart (q i)).target := by
      have R := T.core_in_target i x.property
      rwa [Tq i] at R
    have pz (x : T.core i) : 0<(pressurePoly i z).val.1 x := by
      rw [pp z zJ]
      exact Z (q i) x.val (cp x)
    have atoms : ∀ᶠ v in 𝓝 z,∀ x∈W,∀ j,
        (a i j v).val.1 x=actualFillingWrittenGraphAtom ((S v).G (q i))
          ((S v).slope (q i)) ((S v).read (q i)) j x.val := by
      filter_upwards [tails,sr] with v V R x X j
      rw [R.1,R.2.1,R.2.2]
      exact aR i v V x X j
    obtain ⟨F,FD,Fr⟩ := actualFilling_native_Holder_same_pressure_and_physical_values_give_strict_meancurrent_row
      (E:=E) A (q i) Subtype.val W (fun x _=>cp x) α α₀ z
      (a i) (aS i) pz (ρ i) (fun x _=>ρR i x) S atoms
    exact ⟨F,FD,Fr.mono (fun v V x X=>by simpa only [Tq i] using V x X)⟩
  obtain ⟨F,L,FL,Fr⟩ := actualFilling_choose_same_finite_Holder_rows_and_glue_physical_residual
    (E:=E) A he T α dense S z patches
  refine ⟨F,L,S,FL,?_⟩
  filter_upwards [Fr,success,sr] with v V C R
  exact ⟨V,C,R⟩

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_the_real_horizontal_family_has_its_own_strict_local_Banach_equation_without_a_polynomial_metric_parameter
