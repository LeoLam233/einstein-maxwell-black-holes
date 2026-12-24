import integration_tod3.SpinActualNativeParallelSpinCoframe
import integration_tod3.RecoveryActualSpatialPoincare

/-! The parallel-spin construction gives three closed smooth rows of the
same physical coframe. Their primitive uses the true chart, and its
derivative reads the exact original coframe. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter PairedGeometry
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_native_parallel_spin_coframe_smooth
    (Ω : Set SpaceModel) (h : SpatialCov2) (z : SpaceModel→Spin)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) Ω)
    (S : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (P : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (Z : ∀ m,ContDiffOn ℝ ∞ (fun y=>z y m) Ω)
    (a b : Ix3) :
    ContDiffOn ℝ ∞ (fun y=>actualNativeParallelSpinCoframe h z y a b) Ω := by
  let q : SpaceModel→NativeSpinQuaternion := fun y=>actualNativeQuaternionOfSpin (z y)
  have q0 : ContDiffOn ℝ ∞ (fun y=>(q y).1) Ω :=
    Complex.reCLM.contDiff.comp_contDiffOn (Z 0)
  have qv (k : Ix3) : ContDiffOn ℝ ∞ (fun y=>(q y).2 k) Ω := by
    fin_cases k
    · exact Complex.imCLM.contDiff.comp_contDiffOn (Z 1)
    · exact (Complex.reCLM.contDiff.comp_contDiffOn (Z 1)).neg
    · exact Complex.imCLM.contDiff.comp_contDiffOn (Z 0)
  have R (a b : Ix3) : ContDiffOn ℝ ∞ (fun y=>nativeSpinQMatrix (q y) a b) Ω := by
    let e := fun k=>(1:SpinRealMatrix) k b
    have E : (fun y=>nativeSpinQMatrix (q y) a b)=(fun y=>(((q y).1)^2-dot (q y).2 (q y).2)*e a+
      2*(q y).2 a*(q y).2 b-2*(q y).1*cross3 (q y).2 e a) :=
      funext (fun y=>actual_native_SpinQMatrix_slot_law _ _ _)
    have D : ContDiffOn ℝ ∞ (fun y=>dot (q y).2 (q y).2) Ω :=
      (((qv 0).mul (qv 0)).add ((qv 1).mul (qv 1))).add ((qv 2).mul (qv 2))
    have C : ContDiffOn ℝ ∞ (fun y=>cross3 (q y).2 e a) Ω := by
      fin_cases a
      · exact ((qv 1).mul contDiffOn_const).sub ((qv 2).mul contDiffOn_const)
      · exact ((qv 2).mul contDiffOn_const).sub ((qv 0).mul contDiffOn_const)
      · exact ((qv 0).mul contDiffOn_const).sub ((qv 1).mul contDiffOn_const)
    rw [E]
    exact ((((q0.pow 2).sub D).mul contDiffOn_const).add
      ((contDiffOn_const.mul (qv a)).mul (qv b))).sub ((contDiffOn_const.mul q0).mul C)
  obtain ⟨D,_⟩ := actual_native_spin_frames_smooth Ω h H S P
  simp only [actualNativeParallelSpinCoframe,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three]
  exact (((R 0 a).mul (D 0 b)).add ((R 1 a).mul (D 1 b))).add ((R 2 a).mul (D 2 b))

theorem actual_native_parallel_spin_coframe_is_closed
    (Ω : Set SpaceModel) (O : IsOpen Ω)
    (h : SpatialCov2) (z : SpaceModel→Spin) (x : SpaceModel) (hx : x∈Ω)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) Ω)
    (S : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (P : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (D : ∀ m,DifferentiableAt ℝ (fun y=>z y m) x)
    (Z : ∀ i,actualNativeSpinCov h i z x=0) (a i j : Ix3) :
    normCutSpatialPartial (fun y=>actualNativeParallelSpinCoframe h z y a j) x i=
      normCutSpatialPartial (fun y=>actualNativeParallelSpinCoframe h z y a i) x j := by
  let B := actualNativeParallelSpinCoframe h z
  have E (i : Ix3) : actualNativeSpinPartialMatrix B i x=B x*actualNativeSpinGamma h i x :=
    actual_native_parallel_spin_coframe_covariant_constant Ω O h x hx H S P z D i (Z i)
  change actualNativeSpinPartialMatrix B i x a j=actualNativeSpinPartialMatrix B j x a i
  rw [E i,E j,Matrix.mul_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  have em : ∀ᶠ y in 𝓝 x,y∈Ω := O.mem_nhds hx
  rw [actual_native_spatial_christoffel_torsion_free h x (em.mono S) i j k]

theorem actual_native_parallel_spin_coframe_local_primitives
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (z : SpaceModel→Spin)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) Ω)
    (S : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (P : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (Z : ∀ m,ContDiffOn ℝ ∞ (fun y=>z y m) Ω)
    (par : ∀ x∈Ω,∀ i,actualNativeSpinCov h i z x=0)
    (x : SpaceModel) (hx : x∈Ω) :
    ∃ r>0,Metric.ball x r⊆Ω ∧ ∃ f : Ix3→SpaceModel→ℝ,
      ∀ y∈Metric.ball x r,∀ a,HasFDerivAt (f a)
        (actualNativeSpatialRow (actualNativeParallelSpinCoframe h z y) a) y := by
  obtain ⟨r,hr,br⟩ := Metric.isOpen_iff.mp O x hx
  let V := Metric.ball x r
  have E (a : Ix3) : ∃ f : SpaceModel→ℝ,∀ y∈V,
      HasFDerivAt f (actualNativeSpatialRow (actualNativeParallelSpinCoframe h z y) a) y := by
    refine actual_native_spatial_coframe_poincare _ a V Metric.isOpen_ball (convex_ball x r) ?_ ?_
    · exact fun j=>((actual_native_parallel_spin_coframe_smooth Ω h z H S P Z a j).mono br).differentiableOn
        (by simp)
    · intro y hy i j
      exact actual_native_parallel_spin_coframe_is_closed Ω O h z y (br hy) H S P
        (fun m=>((Z m).contDiffAt (O.mem_nhds (br hy))).differentiableAt (by simp)) (par y (br hy)) a i j
  choose f hf using E
  exact ⟨r,hr,br,f,fun y hy a=>hf a y hy⟩

#print axioms actual_native_parallel_spin_coframe_smooth
#print axioms actual_native_parallel_spin_coframe_is_closed
#print axioms actual_native_parallel_spin_coframe_local_primitives
end
end EMClassification.Tod3.SpinClifford
