import C30RTod5HorizontalJointPhysicalCoefficientR3
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_PHYSICAL_HEIGHT_JET_FAMILIES_R2
import TOD4_GRAPH_ACTUAL_FILLING_NATIVE_ADM_REGISTER_SAME_HEIGHT
import GEODESIC_ACTUAL_MATRIX_INVERSE_REGULARITY_R2

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace Matrix Metric ContinuousLinearMap
open Tod3.StationaryRicci Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators BoundedContinuousFunction
noncomputable section

local instance (K : Set SpaceModel) (α : ℝ) : NormedAddCommGroup (actualGraphHolderSubmodule K α) :=
  (actualGraphHolderSubmodule K α).normedAddCommGroup
local instance (K : Set SpaceModel) (α : ℝ) : NormedSpace ℝ (actualGraphHolderSubmodule K α) :=
  Submodule.normedSpace (actualGraphHolderSubmodule K α)

private theorem actualGraph_joint_physical_coefficient_spatial_axis_is_one_true_smooth_parameter_slot
    (f : (ℝ×SpaceModel)→ℝ) (O : Set (ℝ×SpaceModel)) (Oo : IsOpen O)
    (c : ContDiffOn ℝ ∞ f O) (v : SpaceModel) :
    ContDiffOn ℝ ∞ (fun p : ℝ×SpaceModel=>chartDirectional v (fun x=>f (p.1,x)) p.2) O := by
  have F : ContDiffOn ℝ ∞ (fderiv ℝ f) O := c.fderiv_of_isOpen Oo (m:=∞) (by simp)
  have shifted (p : ℝ×SpaceModel) (P : p∈O) :
      chartDirectional v (fun x=>f (p.1,x)) p.2=(fderiv ℝ f p) (0,v) := by
    let j : SpaceModel→ℝ×SpaceModel := fun x=>(p.1,x)
    have dj : HasFDerivAt j (ContinuousLinearMap.inr ℝ ℝ SpaceModel) p.2 :=
      (hasFDerivAt_const (c:=p.1) p.2).prodMk (hasFDerivAt_id p.2)
    have D := ((c.contDiffAt (Oo.mem_nhds P)).differentiableAt (by simp)).hasFDerivAt
    exact congrArg (fun L : SpaceModel→L[ℝ]ℝ=>L v) (D.comp p.2 dj).fderiv
  exact (F.clm_apply (contDiffOn_const (c:=((0,v):ℝ×SpaceModel)))).congr shifted

private theorem actualGraph_all_true_stationary_metric_atoms_are_jointly_smooth_in_the_same_horizontal_parameter
    (G : ℝ→Cov2) (r : SpaceModel→SpaceTimeModel)
    (O : Set (ℝ×SpaceModel)) (Oo : IsOpen O)
    (smooth : ∀ i j,ContDiffOn ℝ ∞ (fun q : ℝ×SpaceModel=>G q.1 (r q.2) i j) O)
    (negative : ∀ q∈O,(G q.1 (r q.2)).det<0) (j : ActualFillingPhysicalJetAtom) :
    ContDiffOn ℝ ∞ (fun q : ℝ×SpaceModel=>
      actualFillingWrittenGraphAtom (G q.1) (fun _ _=>0) r j q.2) O := by
  let F := fun q : ℝ×SpaceModel=>G q.1 (r q.2)
  have P (i j : Ix4) : ContDiffOn ℝ ∞ (fun q=>(F q)⁻¹ i j) O :=
    actualMatrix_inverse_coefficient_contDiffOn O F smooth (fun q Q=>(negative q Q).ne) i j
  have V : ContDiffOn ℝ ∞ (fun q=>Real.sqrt (-(F q).det)) O :=
    ((actualMatrix_det_contDiffOn O F smooth).neg).sqrt (fun q Q=>neg_ne_zero.mpr (negative q Q).ne)
  cases j with
  | literal a => exact contDiffOn_const
  | inv i j => exact P i j
  | invAxis a i j =>
    exact actualGraph_joint_physical_coefficient_spatial_axis_is_one_true_smooth_parameter_slot
      (fun q=>(F q)⁻¹ i j) O Oo (P i j) (endUnitAxis a)
  | sqrtVolume => exact V
  | volumeAxis a =>
    exact actualGraph_joint_physical_coefficient_spatial_axis_is_one_true_smooth_parameter_slot
      (fun q=>Real.sqrt (-(F q).det)) O Oo V (endUnitAxis a)
  | slope _ => exact contDiffOn_const
  | slopeAxis i j =>
    have A : (fun q : ℝ×SpaceModel=>actualFillingWrittenGraphAtom (G q.1)
        (fun _ _=>0) r (.slopeAxis i j) q.2)=(fun _=>0) := by
      funext q
      change (fderiv ℝ (fun _ : SpaceModel=>(0:ℝ)) q.2) (endUnitAxis i)=0
      have e := (hasFDerivAt_const (𝕜:=ℝ) (c:=(0:ℝ)) q.2).fderiv
      exact congrArg (fun A : SpaceModel→L[ℝ]ℝ=>A (endUnitAxis i)) e
    rw [A]
    exact contDiffOn_const

variable {B ι : Type*} [TopologicalSpace B] [Fintype ι]

set_option maxHeartbeats 0 in
/-- The genuine horizontal stationary family and its own
normalized height produce the seven exact coefficient/jet
classes used by the ordinary compact IFT. No metric jet is
substituted by a polynomial in the deformation parameter.
The slope and Hessian slots remain the true bounded
linear readings of the same height. -/
theorem actualFilling_the_same_horizontal_joint_stationary_coefficients_and_own_height_supply_the_true_strict_Holder_atoms
    (A : ActualSpatialMetricAtlas B) (T : ActualFillingHolderAtlas B ι) (i : ι) (p : B)
    (Ti : T.chart i=A.chart p) (α : ℝ) (α₀ : 0<α) (α₁ : α≤1) (x₀ : B)
    (Kc : IsCompact (T.core i : Set SpaceModel)) (Kv : Convex ℝ (T.core i : Set SpaceModel))
    (diam : ∀ x∈T.core i,∀ y∈T.core i,‖x-y‖≤1)
    (G : ℝ→Cov2) (O : Set (ℝ×SpaceModel)) (Oo : IsOpen O)
    (z : ℝ×ActualFillingNormalizedHolderDomain T α x₀) (r : ℝ) (r₀ : 0<r)
    (sub : Icc (z.1-r) (z.1+r)×ˢT.core i⊆O)
    (smooth : ∀ a b,ContDiffOn ℝ ∞
      (fun q : ℝ×SpaceModel=>G q.1 (actualFillingNativeADMRead p q.2) a b) O)
    (negative : ∀ q∈O,(G q.1 (actualFillingNativeADMRead p q.2)).det<0) :
    let E := ℝ×ActualFillingNormalizedHolderDomain T α x₀
    ∃ a : ActualFillingPhysicalJetAtom→E→actualGraphHolderSubmodule (T.core i) α,
      (∀ j,ActualFillingHasStrictHolderDerivative α z (a j))∧
      ∀ t : E,t.1∈Icc (z.1-r) (z.1+r)→∀ x : T.core i,
        x.val∈interior (T.core i)→∀ j,(a j t).val.1 x=
          actualFillingWrittenGraphAtom (G t.1) (actualFillingNativeGraphSlope A t.2.val.1 p)
            (actualFillingNativeADMRead p) j x.val := by
  classical
  intro E
  let F (j : ActualFillingPhysicalJetAtom) (q : ℝ×SpaceModel) :=
    actualFillingWrittenGraphAtom (G q.1) (fun _ _=>0) (actualFillingNativeADMRead p) j q.2
  have C (j : ActualFillingPhysicalJetAtom) : ContDiffOn ℝ ∞ (F j) O :=
    actualGraph_all_true_stationary_metric_atoms_are_jointly_smooth_in_the_same_horizontal_parameter
      G (actualFillingNativeADMRead p) O Oo smooth negative j
  choose Q d Qr dr dQ using (fun j : ActualFillingPhysicalJetAtom=>
    actualGraph_the_original_joint_smooth_physical_coefficient_is_a_strict_Holder_parameter_family
      (T.core i) Kc Kv diam α α₀ α₁ z.1 r r₀ (F j) O Oo sub (C j))
  let a : ActualFillingPhysicalJetAtom→E→actualGraphHolderSubmodule (T.core i) α
    | .slope j => actualFillingNativeGlobalSlopeSlot T α x₀ i j
    | .slopeAxis l j => actualFillingNativeGlobalSlopeAxisSlot T α x₀ i l j
    | j => fun t=>Q j t.1
  have strict (j : ActualFillingPhysicalJetAtom) :
      ActualFillingHasStrictHolderDerivative α z (fun t : E=>Q j t.1) :=
    ⟨_,(dQ j).comp z (ContinuousLinearMap.fst ℝ ℝ (ActualFillingNormalizedHolderDomain T α x₀)).hasStrictFDerivAt⟩
  refine ⟨a,?_,?_⟩
  · intro j
    cases j with
    | literal a => exact strict (.literal a)
    | inv a b => exact strict (.inv a b)
    | invAxis k a b => exact strict (.invAxis k a b)
    | sqrtVolume => exact strict .sqrtVolume
    | volumeAxis k => exact strict (.volumeAxis k)
    | slope k => exact ⟨_,(actualFillingNativeGlobalSlopeSlot T α x₀ i k).hasStrictFDerivAt⟩
    | slopeAxis j k => exact ⟨_,(actualFillingNativeGlobalSlopeAxisSlot T α x₀ i j k).hasStrictFDerivAt⟩
  · intro t Y x X j
    cases j with
    | literal c => exact Qr (.literal c) t.1 Y x
    | inv a b => exact Qr (.inv a b) t.1 Y x
    | invAxis k a b => exact Qr (.invAxis k a b) t.1 Y x
    | sqrtVolume => exact Qr .sqrtVolume t.1 Y x
    | volumeAxis k => exact Qr (.volumeAxis k) t.1 Y x
    | slope k =>
      change (actualFillingNativeGlobalSlopeSlot T α x₀ i k t).val.1 x=
        chartDirectional (endUnitAxis k) (t.2.val.1∘(A.chart p).symm)
          (actualAxisRepack (actualFillingNativeADMRead p x.val)).2
      rw [actualFillingNativeADMRead,actualAxisRepack.apply_symm_apply,←Ti]
      exact (actualFilling_native_global_slope_reads_same_true_chart_jet T α α₀ x₀ i t x.val X).1 k
    | slopeAxis k j =>
      have E : (fun y=>actualFillingNativeGraphSlope A t.2.val.1 p (actualFillingNativeADMRead p y) j)
          =chartDirectional (endUnitAxis j) (t.2.val.1∘(T.chart i).symm) := by
        funext y
        change chartDirectional (endUnitAxis j) (t.2.val.1∘(A.chart p).symm)
          (actualAxisRepack (actualFillingNativeADMRead p y)).2=_
        rw [actualFillingNativeADMRead,actualAxisRepack.apply_symm_apply,Ti]
      change (actualFillingNativeGlobalSlopeAxisSlot T α x₀ i k j t).val.1 x=
        chartDirectional (endUnitAxis k)
          (fun y=>actualFillingNativeGraphSlope A t.2.val.1 p (actualFillingNativeADMRead p y) j) x.val
      rw [E]
      exact (actualFilling_native_global_slope_reads_same_true_chart_jet T α α₀ x₀ i t x.val X).2 k j

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFilling_the_same_horizontal_joint_stationary_coefficients_and_own_height_supply_the_true_strict_Holder_atoms
