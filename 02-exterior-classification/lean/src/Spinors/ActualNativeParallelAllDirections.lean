import integration_tod3.SpinActualRealToNativeParallelSpinor
import integration_tod3.SpinActualParallelSpinChart

/-! The real rows of the genuine weak limit in three Cartesian
directions imply its original plus-connection equation for
every physical tangent. This permits the actual parallel
transport norm argument, not a preferred-coordinate substitute. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4 SpinWeak SpinCompactness
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11500000

def actualNativeSpatialBasisLinear {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (Z : Ix3→V) : SpaceModel→ₗ[ℝ] V where
  toFun := fun w=>∑ i : Ix3,w i • Z i
  map_add' v w := by
    simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [RingHom.id_apply,PiLp.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]

theorem actual_nativeSpatialBasisLinear_reads_own_axis {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (Z : Ix3→V) (i : Ix3) :
    actualNativeSpatialBasisLinear Z (endUnitAxis i)=Z i := by
  change (∑ k : Ix3,((if i=k then 1 else 0):ℝ) • Z k)=_
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ h
    rw [ite_eq_right (Ne.symm h),zero_smul]
  · simp

def actualNativeWrittenSpinConnectionLinearInGamma (z : Spin) : Tangent→ₗ[ℝ] Spin where
  toFun := fun a=>writtenSpinConnection a z
  map_add' u v := by
    funext i
    fin_cases i <;> apply Complex.ext <;> unfold writtenSpinConnection <;> spin_components
  map_smul' c v := by
    funext i
    fin_cases i <;> apply Complex.ext <;> unfold writtenSpinConnection <;> spin_components

def actualNativeGammaAtVector (h : SpatialCov2) (x w : SpaceModel) : Tangent :=
  actualNativeSpatialBasisLinear (fun i=>actualNativeSpinFrameGamma h x i) w

def actualNativeCoframeAtVector (h : SpatialCov2) (x w : SpaceModel) : Tangent :=
  actualNativeSpatialBasisLinear (fun i a=>actualSpinCoframe (h x) a i) w

def actualNativePlusLowerAtVector (h : SpatialCov2) (x : SpaceModel)
    (E : Tangent) (z : Spin) : SpaceModel→ₗ[ℝ] Spin :=
  -(actualNativeWrittenSpinConnectionLinearInGamma z).comp
    (actualNativeSpatialBasisLinear (fun i=>actualNativeSpinFrameGamma h x i))-
    (1/2:ℝ) • (actualNativeCliffordOnSpin E).comp
      ((actualNativeCliffordOnVector z).comp
        (actualNativeSpatialBasisLinear (fun i a=>actualSpinCoframe (h x) a i)))

theorem actual_native_plus_lower_direction_reads_same_chart_axis
    (h : SpatialCov2) (x : SpaceModel) (E : Tangent) (z : Spin) (i : Ix3) :
    actualNativePlusLowerAtVector h x E z (endUnitAxis i)=
      actualNativePlusCoordinateLower h x E i z := by
  change -writtenSpinConnection (actualNativeSpatialBasisLinear _ (endUnitAxis i)) z-
      (1/2:ℝ) • clV E (clV (actualNativeSpatialBasisLinear _ (endUnitAxis i)) z)=_
  rw [actual_nativeSpatialBasisLinear_reads_own_axis,actual_nativeSpatialBasisLinear_reads_own_axis]
  rfl

def actualNativeFirstSpinDeriv (q : SpaceModel→Spin) (x : SpaceModel) : SpaceModel→ₗ[ℝ] Spin where
  toFun := fun v j=>fderiv ℝ (fun y=>q y j) x v
  map_add' v w := by
    funext j
    exact map_add (fderiv ℝ (fun y=>q y j) x) v w
  map_smul' c v := by
    funext j
    exact map_smul (fderiv ℝ (fun y=>q y j) x) c v

theorem actual_native_plus_exact_parallel_for_all_physical_vectors
    (h : SpatialCov2) (q : SpaceModel→Spin) (x : SpaceModel) (E : Tangent)
    (p : ∀ i,actualNativeSpinPartial i q x=actualNativePlusCoordinateLower h x E i (q x))
    (w : SpaceModel) :
    (fun j=>fderiv ℝ (fun y=>q y j) x w)=
      -writtenSpinConnection (actualNativeGammaAtVector h x w) (q x)-
        (1/2:ℂ) • clV E (clV (actualNativeCoframeAtVector h x w) (q x)) := by
  let D := actualNativeFirstSpinDeriv q x
  let B := actualNativePlusLowerAtVector h x E (q x)
  have t (i : Ix3) : D (endUnitAxis i)=B (endUnitAxis i) := by
    rw [show _=actualNativePlusCoordinateLower h x E i (q x)
      from actual_native_plus_lower_direction_reads_same_chart_axis h x E (q x) i]
    exact p i
  have S : D w=B w := by
    rw [←sum_smul_endUnitAxis w,map_sum,map_sum]
    simp only [map_smul]
    exact Finset.sum_congr rfl (fun i _=>congrArg (fun v : Spin=>w i • v) (t i))
  have M (v : Spin) : (1/2:ℝ) • v=(1/2:ℂ) • v := by
    funext j
    change ((↑(1/2:ℝ):ℂ)*v j)=(1/2:ℂ)*v j
    norm_num
  change (fun j=>fderiv ℝ (fun y=>q y j) x w)=
    -writtenSpinConnection (actualNativeGammaAtVector h x w) (q x)-
      (1/2:ℝ) • clV E (clV (actualNativeCoframeAtVector h x w) (q x)) at S
  rwa [M] at S
#print axioms actual_native_plus_lower_direction_reads_same_chart_axis
#print axioms actual_native_plus_exact_parallel_for_all_physical_vectors
end
end EMClassification.Tod3.SpinClifford
