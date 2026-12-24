import integration_tod3.SpinActualPhysicalDensityNativeSubwindow
import integration_tod3.SpinActualPlusEnergySmoothNative
import integration_tod3.SpinActualQuaternionRelativeSign
import integration_tod3.SpinActualNormalizedPhysicalCore

/-! Actual manuscript core normalization on the finite union of
the open primitive windows. The same physical mass and folded
source are measured on this open core; the opposing faces of the
full cells are null in its exact native product Lebesgue measure. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinCompactness SpinWeak SpinRegularization
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18300000

namespace ActualC30RMarkedSpinLift
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [SecondCountableTopology M] {A : ActualSpatialMetricAtlas M}

theorem actual_same_book_on_open_core_supplies_ambient_full_cube_inputs
    (F : ActualC30RMarkedSpinLift A) (p : M) (a b c L : ℝ)
    (closed : actualSpaceCubeCL.symm '' actualClosedCube a b c L⊆(A.chart p).target)
    (core : Set M) (coreM : MeasurableSet core)
    (placed : A.physicalImage p (actualSpaceCubeCL ⁻¹' actualOpenCube a b c L)⊆core)
    (E : SpaceModel→Tangent)
    (ES : ∀ j,ContDiffOn ℝ ∞ (fun y=>E y j) (A.chart p).target)
    (sy : ∀ y∈(A.chart p).target,∀ j k,A.metric p y j k=A.metric p y k j)
    (po : ∀ y∈(A.chart p).target,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v)
    (Q : NativeSpinQuaternion) (Q₁ : nativeSpinQNorm Q=1)
    (τ : ℕ→M→ℝ) (τS : ∀ n,SmoothRealScalar A (τ n)) (τ₀ : ∀ n x,0<τ n x)
    (ψ : ℕ→(∀ x,F.PhysicalFiber x)) (ψS : ∀ n,F.SmoothSection (ψ n))
    (P : ℕ→M→ℝ) (Pm : ∀ n,Measurable (P n)) (P₀ : ∀ n x,x∈core→0≤P n x)
    (PI : ∀ n,IntegrableOn (P n) core A.volume)
    (PL : Tendsto (fun n=>∫ x in core,P n x ∂A.volume) atTop (𝓝 0))
    (K : ℝ) (K₀ : 0≤K) :
    let D := cubeCell a b c L
    let z := fun n y=>nativeSpinQAction (nativeSpinQConj Q) (F.writtenSection (ψ n) p y)
    let t := fun n y=>τ n ((A.chart p).symm y)
    let w := fun n=>F.actualGrowingCoreRescale (A.volume.restrict core) (τ n) (ψ n)
    let q := fun n y=>w n • normalizedSpin (actualNativeRegSpinF (z n) (t n) y) (z n y)
    let R := fun n y=>actualNativeNormalizedPlusJet (A.metric p) (z n) (t n) y (E y)
    let ψu := fun n=>F.actualGrowingCoreUnitSpinor (A.volume.restrict core) (τ n) (ψ n)
    (∀ n,IntegrableOn (fun x=>F.squaredNorm (ψu n x)) core A.volume) →
    (∀ n y,actualSpaceCubeCL y∈actualOpenCube a b c L→
      (∑ i : Ix3,sqSpin (R n y i))≤K*P n ((A.chart p).symm y)) →
    ∃ B : ℝ,0≤B ∧
      (∀ n,(∫ y in D,sqSpin (q n (actualSpaceCubeCL.symm y)) ∂cubeLebesgue)≤B) ∧
      (∀ n,IntegrableOn (fun y=>∑ i : Ix3,sqSpin (R n (actualSpaceCubeCL.symm y) i)) D cubeLebesgue) ∧
      Tendsto (fun n=>∫ y in D,∑ i : Ix3,sqSpin (R n (actualSpaceCubeCL.symm y) i) ∂cubeLebesgue) atTop (𝓝 0) := by
  intro D₀ z t w q R ψu mI ePrice
  let D := actualOpenCube a b c L
  have same : cubeLebesgue.restrict D=cubeLebesgue.restrict D₀ :=
    actual_open_cartesian_cube_same_full_cell_volume a b c L
  let U := actualSpaceCubeCL ⁻¹' D
  let V := A.physicalImage p U
  let e := A.chart p
  let m := fun n x=>F.squaredNorm (ψu n x)
  let G := fun n (y : CubePoint)=>∑ i : Ix3,sqSpin (R n (actualSpaceCubeCL.symm y) i)
  have Dc : D⊆actualClosedCube a b c L := fun y hy=>
    ⟨⟨⟨hy.1.1.1.le,hy.1.1.2.le⟩,⟨hy.1.2.1.le,hy.1.2.2.le⟩⟩,⟨hy.2.1.le,hy.2.2.le⟩⟩
  have Ue : U⊆e.target := fun y hy=>closed ⟨actualSpaceCubeCL y,Dc hy,actualSpaceCubeCL.symm_apply_apply y⟩
  have Dm : MeasurableSet D := (measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioo
  have Du (y : CubePoint) (hy : y∈D) : actualSpaceCubeCL.symm y∈U := by
    change actualSpaceCubeCL (actualSpaceCubeCL.symm y)∈D
    rwa [actualSpaceCubeCL.apply_symm_apply]
  obtain ⟨B,B₀,price⟩ := A.actual_same_native_subwindow_paid_by_physical_h_density p a b c L closed D Dm Dc
  have Zs (n : ℕ) (j : Fin 2) : ContDiffOn ℝ ∞ (fun y=>z n y j) e.target :=
    actual_native_spin_quaternion_action_is_smooth (fun _=>nativeSpinQConj Q)
      (F.writtenSection (ψ n) p) contDiffOn_const (fun _=>contDiffOn_const) (ψS n p) j
  have vS (n : ℕ) : F.SmoothSection (ψu n) :=
    F.actual_growing_same_chart_core_normalized_test_smooth (A.volume.restrict core) (τ n) (ψ n) (τS n) (τ₀ n) (ψS n)
  have mM (n : ℕ) : Measurable (m n) :=
    (F.physical_squaredNorm_continuous_from_native_tests (ψu n) (fun p j=>(vS n p j).continuousOn)).measurable
  have qSq (n : ℕ) (y : SpaceModel) (hy : y∈U) :
      sqSpin (q n y)=m n (e.symm y) := by
    have T := F.actual_growing_unit_spinor_true_native_marked_read (A.volume.restrict core) (τ n) (ψ n)
      p y (Ue hy) (nativeSpinQConj Q) (by rw [actual_native_quaternion_conj_norm,Q₁])
    change nativeSpinQAction (nativeSpinQConj Q) (F.writtenSection (ψu n) p y)=q n y at T
    rw [←T,actual_c30r_spin_quaternion_norm,actual_native_quaternion_conj_norm,Q₁,one_mul]
    exact (F.squaredNorm_writtenSection (ψu n) p y (Ue hy)).symm
  have mass (n : ℕ) : (∫ y in D,sqSpin (q n (actualSpaceCubeCL.symm y)) ∂cubeLebesgue)≤B := by
    have Bm := price (m n) (mM n) (fun x _=>F.actual_marked_squaredNorm_nonnegative _)
      ((mI n).mono_set placed)
    have J : (∫ x in V,m n x ∂A.volume)≤1 :=
      (setIntegral_mono_set (mI n) (ae_of_all _ fun _=>F.actual_marked_squaredNorm_nonnegative _)
        (ae_of_all A.volume (fun _ hx=>placed hx))).trans
        (F.actual_growing_same_physical_normalized_mass_on_whole_core (A.volume.restrict core) (τ n) (ψ n)).2
    have ad : (fun y=>sqSpin (q n (actualSpaceCubeCL.symm y)))=ᵐ[cubeLebesgue.restrict D]
        (fun y=>m n (e.symm (actualSpaceCubeCL.symm y))) :=
      (ae_restrict_mem Dm).mono fun y hy=>qSq n _ (Du y hy)
    rw [integral_congr_ae ad]
    exact Bm.2.trans ((mul_le_mul_of_nonneg_left J B₀.le).trans_eq (mul_one _))
  have GC (n : ℕ) : ContinuousOn (G n) D := by
    have S := actual_native_plus_energy_is_smooth_on_own_chart e.target e.open_target (A.metric p)
      E (A.metricSmooth p) sy po ES (z n) (t n) (Zs n) (τS n p) (fun y _=>τ₀ n _)
    exact S.continuousOn.comp actualSpaceCubeCL.symm.continuousOn (fun y hy=>Ue (Du y hy))
  have GI (n : ℕ) : IntegrableOn (G n) D cubeLebesgue := by
    have I := (price (P n) (Pm n) (fun x hx=>P₀ n x (placed hx)) ((PI n).mono_set placed)).1
    refine (I.const_mul K).mono' ((GC n).aestronglyMeasurable Dm) ((ae_restrict_mem Dm).mono fun y hy=>?_ )
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _=>actual_sqSpin_nonneg _)]
    exact ePrice n _ (Du y hy)
  have GB (n : ℕ) : (∫ y in D,G n y ∂cubeLebesgue)≤K*B*(∫ x in core,P n x ∂A.volume) := by
    have Vn := price (P n) (Pm n) (fun x hx=>P₀ n x (placed hx)) ((PI n).mono_set placed)
    have X := integral_mono_ae (GI n) (Vn.1.const_mul K)
      ((ae_restrict_mem Dm).mono fun y hy=>ePrice n _ (Du y hy))
    rw [integral_const_mul] at X
    have Y := setIntegral_mono_set (PI n) ((ae_restrict_mem coreM).mono (P₀ n))
      (ae_of_all A.volume (fun _ hx=>placed hx))
    calc
      _≤K*(∫ y in D,P n (e.symm (actualSpaceCubeCL.symm y)) ∂cubeLebesgue) := X
      _≤K*(B*(∫ x in V,P n x ∂A.volume)) := mul_le_mul_of_nonneg_left Vn.2 K₀
      _≤K*(B*(∫ x in core,P n x ∂A.volume)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Y B₀.le) K₀
      _=_ := by ring
  have gLim : Tendsto (fun n=>∫ y in D,G n y ∂cubeLebesgue) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using PL.const_mul (K*B))
      (Eventually.of_forall fun n=>integral_nonneg fun _=>Finset.sum_nonneg (fun _ _=>actual_sqSpin_nonneg _))
      (Eventually.of_forall GB)
  refine ⟨B,B₀.le,?_,?_,?_⟩
  · intro n
    rw [←same]
    exact mass n
  · intro n
    change Integrable (G n) (cubeLebesgue.restrict D₀)
    rw [←same]
    exact GI n
  · rw [←same]
    exact gLim

#print axioms actual_same_book_on_open_core_supplies_ambient_full_cube_inputs
end ActualC30RMarkedSpinLift
end
end EMClassification.Tod3.SpinClifford