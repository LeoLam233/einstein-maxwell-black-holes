import integration_tod3.StationaryActualTimeChartBasis
import DOC_ACTUAL_FLOWBOX_SMOOTH_PRODUCT
import integration_tod3.StationaryActualErnstPrimitiveBox

/-! Read the original smooth affine-time product without changing its
time field. The cell is an open convex product of a genuine time
interval and a genuine spatial ball, so the normalized primitive box
in the manuscript does not require a separate chart assumption. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter StationaryPrimitive
open scoped Topology ContDiff Manifold
noncomputable section

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def actualAffineTimeCell (q : SpaceModel) (r : ℝ) : Set SpaceTimeModel :=
  actualAxisRepack ⁻¹' (Ioo (-r) r ×ˢ Metric.ball q r)

theorem actual_affineTimeCell_geometry (q : SpaceModel) (r : ℝ) (hr : 0<r) :
    IsOpen (actualAffineTimeCell q r) ∧ Convex ℝ (actualAffineTimeCell q r) ∧
    actualAxisRepack.symm (0,q)∈actualAffineTimeCell q r ∧
    (∃ o∈actualAffineTimeCell q r,axisRead 0 o=0) ∧
    ∀ y∈actualAffineTimeCell q r,
      gaugeTimeProjection (axisRead 0) (eAxis 0) y∈actualAffineTimeCell q r := by
  have hOpen : IsOpen (actualAffineTimeCell q r) :=
    (isOpen_Ioo.prod Metric.isOpen_ball).preimage actualAxisRepack.continuous
  have hConv : Convex ℝ (actualAffineTimeCell q r) :=
    ((convex_Ioo (-r) r).prod (convex_ball q r)).linear_preimage
      actualAxisRepack.toLinearEquiv.toLinearMap
  have c : actualAxisRepack.symm (0,q)∈actualAffineTimeCell q r := by
    unfold actualAffineTimeCell
    rw [Set.mem_preimage,ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨⟨neg_lt_zero.mpr hr,hr⟩,Metric.mem_ball_self hr⟩
  refine ⟨hOpen,hConv,c,⟨_,c,?_⟩,?_⟩
  · rw [←actual_axisRepack_time,ContinuousLinearEquiv.apply_symm_apply]
  · intro y hy
    change actualAxisRepack y∈Ioo (-r) r×ˢ Metric.ball q r at hy
    change actualAxisRepack (y-(axisRead 0 y) • eAxis 0)∈Ioo (-r) r×ˢ Metric.ball q r
    rw [sub_eq_add_neg,←neg_smul,actual_axisRepack_translate,actual_axisRepack_time,add_neg_cancel]
    exact ⟨⟨neg_lt_zero.mpr hr,hr⟩,hy.2⟩

def actualAffineProductRead {N Q : Type*} [TopologicalSpace Q] [ChartedSpace SpaceModel Q]
    (E : N ≃ ℝ×Q) (q : Q) (t : ℝ) (y : SpaceTimeModel) : N :=
  E.symm (t+(actualAxisRepack y).1,(extChartAt CutModel q).symm (actualAxisRepack y).2)

def actualAffineProductWrite {N Q : Type*} [TopologicalSpace Q] [ChartedSpace SpaceModel Q]
    (E : N ≃ ℝ×Q) (q : Q) (t : ℝ) (z : N) : SpaceTimeModel :=
  actualAxisRepack.symm ((E z).1-t,(extChartAt CutModel q) (E z).2)

theorem actual_affineProduct_readWrite {N Q : Type*} [TopologicalSpace Q] [ChartedSpace SpaceModel Q]
    (E : N ≃ ℝ×Q) (q : Q) (t : ℝ) (z : N)
    (hz : (E z).2∈(extChartAt CutModel q).source) :
    actualAffineProductRead E q t (actualAffineProductWrite E q t z)=z := by
  unfold actualAffineProductWrite actualAffineProductRead
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have zt : t+((E z).1-t)=(E z).1 := by ring
  simp only [zt,(extChartAt CutModel q).left_inv hz]
  exact E.symm_apply_apply z

theorem actual_affineProduct_writeRead {N Q : Type*} [TopologicalSpace Q] [ChartedSpace SpaceModel Q]
    (E : N ≃ ℝ×Q) (q : Q) (t : ℝ) (y : SpaceTimeModel)
    (hy : (actualAxisRepack y).2∈(extChartAt CutModel q).target) :
    actualAffineProductWrite E q t (actualAffineProductRead E q t y)=y := by
  unfold actualAffineProductWrite actualAffineProductRead
  rw [Equiv.apply_symm_apply]
  simp only [add_sub_cancel_left,(extChartAt CutModel q).right_inv hy]
  exact actualAxisRepack.symm_apply_apply y

theorem actual_affineProduct_stationary_parameter
    (H : ClassificationInput (M:=M) (S:=S))
    (E : H.actualOutsideOpen ≃ ℝ×OrbitSpace H.flow H.outside)
    (hE : ∀ s : ℝ,∀ q : OrbitSpace H.flow H.outside,
      (E.symm (s,q)).val=H.flow.eval s (E.symm (0,q)).val)
    (q : OrbitSpace H.flow H.outside) (t : ℝ) (y : SpaceTimeModel) (s : ℝ) :
    let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
    (actualAffineProductRead E q t (y+s • eAxis 0)).val=
      H.flow.eval s (actualAffineProductRead E q t y).val := by
  let _ : ChartedSpace SpaceModel (OrbitSpace H.flow H.outside) := H.actualOrbitChartedSpace
  unfold actualAffineProductRead
  rw [actual_axisRepack_translate]
  let v := (extChartAt CutModel q).symm (actualAxisRepack y).2
  change (E.symm (t+((actualAxisRepack y).1+s),v)).val=
    H.flow.eval s (E.symm (t+(actualAxisRepack y).1,v)).val
  rw [hE _ v,hE (t+(actualAxisRepack y).1) v,←H.flow.add]
  rw [show t+((actualAxisRepack y).1+s)=s+(t+(actualAxisRepack y).1) by ring]

#print axioms actual_affineTimeCell_geometry
#print axioms actual_affineProduct_readWrite
#print axioms actual_affineProduct_writeRead
#print axioms actual_affineProduct_stationary_parameter
end
end EMClassification.Tod3.ChartCovariance

