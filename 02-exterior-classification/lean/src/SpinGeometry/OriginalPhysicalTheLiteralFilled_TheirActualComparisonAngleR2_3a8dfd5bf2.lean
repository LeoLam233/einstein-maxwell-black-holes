import C30RTod5TheSameActualFilledReflectionPreservesTheMaximalEquationAndForcesTheGraphEvenR4
import C30RTod5TheActualFixedComparisonHeightHasOneContinuousPhysicalAngleR3

/-! On the actual reflected closed filling, the height of the graph and
the height defining the comparison clock are transported by the same
stationary isometry. Their two pressures and their normalized mixed
angle are scalars on the two actual pages, not separately priced data. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap
open Tod3.SpinClifford Tod3.ChartCovariance Tod3.SwitchedFlux Tod3.StationaryTransform
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

variable {B : Type*} [TopologicalSpace B] [ChartedSpace SpaceModel B]
  [T2Space B] [IsManifold CutModel ∞ B] [MeasurableSpace B] [BorelSpace B]
  [Nonempty B] [SecondCountableTopology B] [CompactSpace B] [PreconnectedSpace B]

private theorem same_reflection_conormal_pair
    (C K Q : Matrix Ix4 Ix4 ℝ) (a b : Ix4→ℝ) (ck : C*K=1) :
    (C.transpose *ᵥ a) ⬝ᵥ ((K*Q*K.transpose) *ᵥ (C.transpose *ᵥ b))=
      a ⬝ᵥ (Q *ᵥ b) := by
  rw [(actualFilling_stationary_norm_pressure_transport C K Q b ck).1,
    actualFilling_dot_pair_transpose_vector,Matrix.mulVec_mulVec,ck,Matrix.one_mulVec]

private theorem same_reflection_height_conormal
    (A : ActualSpatialMetricAtlas B) (η : B→B) (p q : B)
    (O : Set SpaceModel) (Oo : IsOpen O) (x : SpaceModel) (X : x∈O)
    (F : SpaceModel→SpaceModel) (Fd : DifferentiableAt ℝ F x)
    (fr : ∀ y∈O,(A.chart q).symm (F y)=η ((A.chart p).symm y))
    (u : B→ℝ) (even : ∀ z,u (η z)=u z)
    (ud : DifferentiableAt ℝ (u∘(A.chart q).symm) (F x)) :
    let J := actualSpatialJacobian F x
    let C := actualFillingStationaryBlock J
    actualFillingTimeGraphConormal
        (actualFillingNativeGraphSlope A u p (actualFillingNativeADMRead p x))=
      C.transpose.mulVec (actualFillingTimeGraphConormal
        (actualFillingNativeGraphSlope A u q (actualFillingNativeADMRead q (F x)))) := by
  intro J C
  have eq : (u∘(A.chart p).symm)=ᶠ[𝓝 x] ((u∘(A.chart q).symm)∘F) := by
    filter_upwards [Oo.eventually_mem X] with z Z
    change u ((A.chart p).symm z)=u ((A.chart q).symm (F z))
    rw [fr z Z,even]
  have sl :
      actualFillingNativeGraphSlope A u p (actualFillingNativeADMRead p x)=
        J.transpose.mulVec (actualFillingNativeGraphSlope A u q (actualFillingNativeADMRead q (F x))) := by
    funext i
    simp only [actualFillingNativeGraphSlope,actualFillingNativeADMRead,
      ContinuousLinearEquiv.apply_symm_apply,Matrix.mulVec,dotProduct,Matrix.transpose_apply]
    change fderiv ℝ (u∘(A.chart p).symm) x (endUnitAxis i)=
      ∑ j : Ix3,actualSpatialJacobian F x j i *
        fderiv ℝ (u∘(A.chart q).symm) (F x) (endUnitAxis j)
    rw [eq.fderiv_eq]
    exact actual_spatial_chart_directional_chain F (u∘(A.chart q).symm) x Fd ud i
  rw [sl]
  exact (actualFilling_stationary_block_conormal_pull_same J
    (actualFillingNativeGraphSlope A u q (actualFillingNativeADMRead q (F x)))).symm

/-- Keep both actually written pressures and the same comparison angle
even on the original physical double. Positivity is that of the actual
registered maximal graph; the reflected comparison observer does not
require a separate angle bound, a new clock, or a new normalization. -/
theorem c30rTod2_the_same_actual_reflection_preserves_both_measured_clock_pressures_and_the_normalized_comparison_angle
    (A : ActualSpatialMetricAtlas B) (D : ActualFillingNativeADMAtlas A)
    (s : ℝ) (η : B→B) (M : C30RTod5TrueStationarySpatialAction A D s η)
    (u w : B→ℝ)
    (Uc : ∀ p,ContDiffOn ℝ 2 (u∘(A.chart p).symm) (A.chart p).target)
    (Wc : ∀ p,ContDiffOn ℝ 2 (w∘(A.chart p).symm) (A.chart p).target)
    (P : D.pressureAdmissible s u)
    (uEven : ∀ x,u (η x)=u x) (wEven : ∀ x,w (η x)=w x) :
    let V := D.registerSameHeight s u Uc P
    ∀ (p x : B),x∈(A.chart p).source→
      V.writtenPressure p (A.chart p x)=V.writtenPressure (η x) (A.chart (η x) (η x)) ∧
      V.writtenFixedComparisonPressure w p (A.chart p x)=
        V.writtenFixedComparisonPressure w (η x) (A.chart (η x) (η x)) ∧
      V.writtenFixedComparisonAngle w p (A.chart p x)=
        V.writtenFixedComparisonAngle w (η x) (A.chart (η x) (η x)) := by
  intro V p x X
  let y := A.chart p x
  have Y : y∈(A.chart p).target := (A.chart p).map_source X
  obtain ⟨q,O,Oo,yO,_OT,fc,fr,metric⟩ := M.2 p y Y
  let F := (A.chart q)∘η∘(A.chart p).symm
  let z := F y
  let J := actualSpatialJacobian F y
  let C := actualFillingStationaryBlock J
  let K := actualFillingStationaryBlock J⁻¹
  let G := D.metricAt s q (actualFillingNativeADMRead q z)
  let H := D.metricAt s p (actualFillingNativeADMRead p y)
  let a := actualFillingTimeGraphConormal (actualFillingNativeGraphSlope A u q (actualFillingNativeADMRead q z))
  let a' := actualFillingTimeGraphConormal (actualFillingNativeGraphSlope A u p (actualFillingNativeADMRead p y))
  let b := actualFillingTimeGraphConormal (actualFillingNativeGraphSlope A w q (actualFillingNativeADMRead q z))
  let b' := actualFillingTimeGraphConormal (actualFillingNativeGraphSlope A w p (actualFillingNativeADMRead p y))
  have Z : z∈(A.chart q).target := (fr y yO).1
  have zr : (A.chart q).symm z=η x :=
    (fr y yO).2.1.trans (congrArg η ((A.chart p).left_inv X))
  have Zs : η x∈(A.chart q).source := zr ▸ (A.chart q).map_target Z
  have zz : z=A.chart q (η x) :=
    ((congrArg (fun a : B=>A.chart q a) zr).symm.trans ((A.chart q).right_inv Z)).symm
  have U : IsUnit J.det := isUnit_iff_ne_zero.mpr (fr y yO).2.2
  have gU : IsUnit G.det := isUnit_iff_ne_zero.mpr
    (actualFilling_native_ADM_metric_same_negative_and_symmetric D s q z Z).1.ne
  have ck : C*K=1 := by
    change actualFillingStationaryBlock J*actualFillingStationaryBlock J⁻¹=1
    rw [actualFilling_stationary_block_product,Matrix.mul_nonsing_inv _ U,actualFilling_stationary_block_one]
  have met : H=C.transpose*G*C := metric y yO
  have inv : H⁻¹=K*G⁻¹*K.transpose := by
    rw [met]
    exact actualFilling_stationary_written_inverse_pull J G U gU
  have FD : DifferentiableAt ℝ F y := (fc.contDiffAt (Oo.mem_nhds yO)).differentiableAt (by norm_num)
  have ap : a'=C.transpose.mulVec a :=
    same_reflection_height_conormal A η p q O Oo y yO F FD (fun l L=>(fr l L).2.1)
      u uEven (((Uc q).contDiffAt ((A.chart q).open_target.mem_nhds Z)).differentiableAt (by norm_num))
  have bp : b'=C.transpose.mulVec b :=
    same_reflection_height_conormal A η p q O Oo y yO F FD (fun l L=>(fr l L).2.1)
      w wEven (((Wc q).contDiffAt ((A.chart q).open_target.mem_nhds Z)).differentiableAt (by norm_num))
  have pp : V.writtenPressure p y=V.writtenPressure q z := by
    change stationaryGraphPressure (D.metricAt s p) (actualFillingNativeGraphSlope A u p)
      (actualFillingNativeADMRead p y)=stationaryGraphPressure (D.metricAt s q)
        (actualFillingNativeGraphSlope A u q) (actualFillingNativeADMRead q z)
    rw [actualFilling_true_pressure_same_full_conormal_quadratic _ _ _
        (actualFilling_native_ADM_metric_same_negative_and_symmetric D s p y Y).2,
      actualFilling_true_pressure_same_full_conormal_quadratic _ _ _
        (actualFilling_native_ADM_metric_same_negative_and_symmetric D s q z Z).2]
    change -(a' ⬝ᵥ (H⁻¹ *ᵥ a'))=-(a ⬝ᵥ (G⁻¹ *ᵥ a))
    rw [ap,inv]
    exact congrArg Neg.neg (same_reflection_conormal_pair C K G⁻¹ a a ck)
  have qp : c30rTod5WrittenComparisonPressure H b'=c30rTod5WrittenComparisonPressure G b := by
    unfold c30rTod5WrittenComparisonPressure
    rw [bp,inv]
    exact congrArg Neg.neg (same_reflection_conormal_pair C K G⁻¹ b b ck)
  have ab : a' ⬝ᵥ (H⁻¹ *ᵥ b')=a ⬝ᵥ (G⁻¹ *ᵥ b) := by
    rw [ap,bp,inv]
    exact same_reflection_conormal_pair C K G⁻¹ a b ck
  have angles : V.writtenFixedComparisonAngle w p y=V.writtenFixedComparisonAngle w q z := by
    change c30rTod5WrittenComparisonAngle H a' b' (V.writtenPressure p y)=
      c30rTod5WrittenComparisonAngle G a b (V.writtenPressure q z)
    unfold c30rTod5WrittenComparisonAngle
    rw [pp,qp,ab]
  have QS : η x∈(A.chart q).source∩(A.chart (η x)).source := ⟨Zs,A.memSource (η x)⟩
  have readSpace (j : B) (v : SpaceModel) (_ : v∈(A.chart j).target) :
      (actualAxisRepack (V.read j v)).2=v := by
    change (actualAxisRepack (actualFillingNativeADMRead j v)).2=v
    simp only [actualFillingNativeADMRead,ContinuousLinearEquiv.apply_symm_apply]
  have CC := V.fixed_height_pressure_and_angle_are_one_physical_scalar_each w readSpace Wc q (η x) (η x) QS
  have pQ : V.writtenFixedComparisonPressure w p y=V.writtenFixedComparisonPressure w q z := qp
  exact ⟨(pp.trans (congrArg (V.writtenPressure q) zz)).trans
      (V.writtenPressure_same_physical_point q (η x) (η x) QS),
    (pQ.trans (congrArg (V.writtenFixedComparisonPressure w q) zz)).trans CC.1,
    (angles.trans (congrArg (V.writtenFixedComparisonAngle w q) zz)).trans CC.2⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod2_the_same_actual_reflection_preserves_both_measured_clock_pressures_and_the_normalized_comparison_angle
