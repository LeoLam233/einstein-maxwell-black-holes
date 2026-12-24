import integration_tod3.SpinActualNativeParallelAllDirections
import integration_tod3.SpinActualParallelSpinChartWitness
import integration_tod3.SpinActualFiniteCoreSamePhysicalSectionGlue

/-! Read the true same physical limit in one of its native frames.
The fixed oriented-frame quaternion alters no fibre norm, and
the real three-axis system becomes the true parallel connection
along every actual spatial vector in the physical chart. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function MeasureTheory Tod4 SpinCompactness SpinWeak TopologicalSpace
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 14500000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem ActualC30RMarkedSpinLift.actual_physical_limit_owns_local_parallel_jet
    (F : ActualC30RMarkedSpinLift A) (ξ : ∀ x,F.PhysicalFiber x)
    (p x : M) (O : Opens CubePoint)
    (E : SpaceModel→Tangent) (z : SpaceModel→Spin) (Q : NativeSpinQuaternion) (Q₁ : nativeSpinQNorm Q=1)
    (h : SpatialCov2) (hSame : h=A.metric p)
    (G : Set SpaceModel) (GSame : G=actualSpaceCubeCL ⁻¹' (O : Set CubePoint))
    (sub : G⊆(A.chart p).target) (xs : x∈(A.chart p).source) (xG : A.chart p x∈G)
    (zs : ∀ j,ContDiffOn ℝ ∞ (fun y=>z y j) G)
    (ES : ∀ j,ContDiffOn ℝ ∞ (fun y=>E y j) G)
    (sy : ∀ y∈G,∀ i j,h y i j=h y j i)
    (po : ∀ y∈G,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (read : ∀ y∈G,F.writtenSection ξ p y=nativeSpinQAction Q (z y))
    (eqn : ∀ y∈G,∀ j,actualNativeSpinPartial j z y=actualNativePlusCoordinateLower h y (E y) j (z y)) :
    Nonempty (ActualParallelSpinChart (fun y=>F.squaredNorm (ξ y)) x) := by
  subst h G
  let h := A.metric p
  let G := actualSpaceCubeCL ⁻¹' (O : Set CubePoint)
  let e := A.chart p
  let S : Set M := e.source∩e ⁻¹' G
  let r := fun y=>actualSpaceCubeCL (e y)
  let v := fun y=>z (actualSpaceCubeCL.symm y)
  let L := fun (y : CubePoint) j=>fderiv ℝ (fun w=>v w j) y
  let e₀ := E ∘ actualSpaceCubeCL.symm
  let V := fun (y w : CubePoint)=>actualNativeCoframeAtVector h (actualSpaceCubeCL.symm y) (actualSpaceCubeCL.symm w)
  let Γ := fun (y w : CubePoint)=>actualNativeGammaAtVector h (actualSpaceCubeCL.symm y) (actualSpaceCubeCL.symm w)
  have Go : IsOpen G := O.isOpen.preimage actualSpaceCubeCL.continuous
  have So : IsOpen S := e.continuousOn.isOpen_inter_preimage e.open_source Go
  have inside : ∀ y∈O,actualSpaceCubeCL.symm y∈G := by
    intro y hy
    change actualSpaceCubeCL (actualSpaceCubeCL.symm y)∈O
    rwa [actualSpaceCubeCL.apply_symm_apply]
  have Zn : ∀ j,ContDiffOn ℝ ∞ (fun y=>v y j) O := fun j=>
    (zs j).comp actualSpaceCubeCL.symm.contDiff.contDiffOn inside
  have En : ∀ j,ContDiffOn ℝ ∞ (fun y=>e₀ y j) O := fun j=>
    (ES j).comp actualSpaceCubeCL.symm.contDiff.contDiffOn inside
  have C (a b : Ix3) : ContDiffOn ℝ ∞ (fun y=>actualSpinCoframe (h y) a b) G :=
    (actual_native_spin_frames_smooth G h (fun a b=>(A.metricSmooth p a b).mono sub) sy po).1 a b
  have Vs (w : CubePoint) (j : Ix3) : ContDiffOn ℝ ∞ (fun y=>V y w j) O := by
    change ContDiffOn ℝ ∞ (fun y=>∑ k : Ix3,(actualSpaceCubeCL.symm w) k*
      actualSpinCoframe (h (actualSpaceCubeCL.symm y)) j k) O
    exact ContDiffOn.sum fun k _=>contDiffOn_const.mul
      ((C j k).comp actualSpaceCubeCL.symm.contDiff.contDiffOn inside)
  have sameNorm (y : M) (hy : y∈S) : F.squaredNorm (ξ y)=sqSpin (v (r y)) := by
    have R := read (e y) hy.2
    rw [F.writtenSection_at_actual_point ξ hy.1] at R
    have E := congrArg sqSpin R
    rw [←F.squaredNorm_same_true_frame ⟨p,hy.1⟩,actual_c30r_spin_quaternion_norm,Q₁,one_mul] at E
    change F.squaredNorm (ξ y)=sqSpin (z (actualSpaceCubeCL.symm (actualSpaceCubeCL (e y))))
    rwa [actualSpaceCubeCL.symm_apply_apply]
  have jet (y : CubePoint) (hy : y∈O) (j : Fin 2) :
      HasFDerivAt (fun w=>v w j) (L y j) y :=
    (((Zn j y hy).contDiffAt (O.isOpen.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have Dh (y : CubePoint) (hy : y∈O) (w : CubePoint) (j : Fin 2) :
      L y j w=(fderiv ℝ (fun a=>z a j) (actualSpaceCubeCL.symm y)) (actualSpaceCubeCL.symm w) := by
    have Zd := (((zs j (actualSpaceCubeCL.symm y) (inside y hy)).contDiffAt
      (Go.mem_nhds (inside y hy))).differentiableAt (by simp)).hasFDerivAt
    have D := Zd.comp y actualSpaceCubeCL.symm.toContinuousLinearMap.hasFDerivAt
    exact congrArg (fun l : CubePoint→L[ℝ] ℂ=>l w) D.fderiv
  refine actual_parallel_spin_witness_from_true_local_continuous_chart x S So ⟨xs,xG⟩ r
    (actualSpaceCubeCL.continuous.comp_continuousOn (e.continuousOn.mono inter_subset_left))
    O (fun _ h=>h.2) _ v sameNorm L jet e₀ V Γ En Vs ?_
  intro y hy w
  have H := actual_native_plus_exact_parallel_for_all_physical_vectors h z (actualSpaceCubeCL.symm y)
    (E (actualSpaceCubeCL.symm y)) (eqn _ (inside y hy)) (actualSpaceCubeCL.symm w)
  calc
    _=(fun j=>(fderiv ℝ (fun a=>z a j) (actualSpaceCubeCL.symm y)) (actualSpaceCubeCL.symm w)) := funext (Dh y hy w)
    _=_ := H

#print axioms ActualC30RMarkedSpinLift.actual_physical_limit_owns_local_parallel_jet
end
end EMClassification.Tod3.SpinClifford
