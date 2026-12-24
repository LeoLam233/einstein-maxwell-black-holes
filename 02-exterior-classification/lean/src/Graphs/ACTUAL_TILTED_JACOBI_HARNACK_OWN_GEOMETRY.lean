import TOD4_GRAPH_ACTUAL_TILTED_JACOBI_POTENTIAL_SMOOTH
import TOD4_GRAPH_ACTUAL_NATIVE_SPATIAL_JACOBI_SMOOTH_PRICES
import TOD4_GRAPH_ACTUAL_ZERO_LAPSE_ACTUAL_SMOOTH_HARNACK_R2
import TOD4_SCHAUDER_ACTUAL_CHOLESKY_COORDINATES

/-! Positivity on the actual spacelike immersion supplies every
metric and integrability hypothesis of the lapse minimum
principle. The coefficient and lapse refer to the same original
ambient fields, even when the Killing slope is exactly zero. -/
namespace EMClassification.Tod4
open Set Function Matrix Metric
open EMClassification.Tod3.SpinClifford EMClassification.Tod3.StationaryRicci
open scoped ContDiff BigOperators Topology
noncomputable section

theorem actualGraph_same_tilted_spacelike_Gram_normalizes
    (G : Cov2) (j : SpaceModel→SpaceTimeModel) (x : SpaceModel)
    (sym : ∀ a b,chartB G (j x) a b=chartB G (j x) b a)
    (pos : ∀ a : Tangent,a≠0→0<spinPhysicalQuadratic (actualGraphImmersionNativeH G j x) a) :
    let h := actualGraphImmersionNativeH G j x
    h.transpose=h ∧ 0<h.det ∧ ∃ E : Matrix Ix3 Ix3 ℝ,IsUnit E.det ∧ E.transpose*h*E=1 := by
  intro h
  have S (i k : Ix3) : h i k=h k i := sym _ _
  obtain ⟨K,D⟩ := actual_spin_coframe_gram_positive h S pos
  let M := actualSpinCoframe h
  have I : IsUnit M.det := isUnit_iff_ne_zero.mpr D.ne'
  let E := M⁻¹
  have E' : M*E=1 := Matrix.mul_nonsing_inv M I
  have Ed : IsUnit E.det := by
    have d := congrArg Matrix.det E'
    rw [Matrix.det_mul,Matrix.det_one] at d
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one d)
  have Hd : 0<h.det := by
    rw [←K,Matrix.det_mul,Matrix.det_transpose]
    exact mul_pos D D
  refine ⟨Matrix.ext (fun i k=>S k i),Hd,E,Ed,?_⟩
  change E.transpose*h*E=1
  rw [←K,←Matrix.mul_assoc,←Matrix.transpose_mul,E',Matrix.transpose_one,Matrix.one_mul,E']

theorem actualGraph_same_tilted_signed_lapse_vanishes_by_actual_written_Jacobi
    (G : Cov2) (j n : SpaceModel→SpaceTimeModel) (T : SpaceTimeModel→SpaceTimeModel)
    (U : Set SpaceTimeModel) (Uo : IsOpen U) (R : ℝ) (R₀ : 0<R)
    (J : MapsTo j (ball (0:SpaceModel) R) U)
    (g : ∀ i k,ContDiffOn ℝ ∞ (fun y=>G y i k) U)
    (sym : ∀ x∈U,∀ a b,chartB G x a b=chartB G x b a) (det : ∀ x∈U,(G x).det≠0)
    (jc : ContDiffOn ℝ ∞ j (ball (0:SpaceModel) R))
    (nc : ContDiffOn ℝ ∞ n (ball (0:SpaceModel) R)) (tc : ContDiffOn ℝ ∞ T U)
    (pos : ∀ x∈ball (0:SpaceModel) R,∀ a : Tangent,a≠0→0<
      spinPhysicalQuadratic (actualGraphImmersionNativeH G j x) a) :
    let q := fun y=>-graphWrittenPair G j n (T∘j) y
    let Q := actualGraphRestrictedKillingPotential G j n
    let h := actualGraphImmersionNativeH G j
    q 0=0 → (∀ x∈ball (0:SpaceModel) R,0≤q x) →
    (∀ x∈ball (0:SpaceModel) R,actualGraphNativeWrittenLaplacian h q x=q x*Q x) →
    ∃ r>0,EqOn q 0 (ball (0:SpaceModel) r) := by
  intro q Q h z nn E
  let O := ball (0:SpaceModel) R
  have ho : IsOpen O := isOpen_ball
  have geom (x : SpaceModel) (X : x∈O) :=
    actualGraph_same_tilted_spacelike_Gram_normalizes G j x (sym _ (J X)) (pos x X)
  obtain ⟨H,_⟩ := actualGraph_same_ambient_induced_metric_and_shape_smooth G j n U O Uo ho J g det jc nc
  have hc : ContDiffOn ℝ ∞ q O :=
    (actualGraph_same_restricted_killing_lapse_smooth G j n T U O J g jc nc tc).neg
  have QC : ContDiffOn ℝ ∞ Q O :=
    actualGraph_same_tilted_restricted_Killing_potential_smooth G j n U O Uo ho J g det jc nc
      (fun x X=>(geom x X).2.1.ne')
  have V := (actualGraph_native_same_raised_gradient_and_current_smooth h q O ho H
    (fun x X=>(geom x X).2.1) hc).1
  refine actualGraph_native_Killing_lapse_local_vanishing_from_actual_Jacobi h q Q R R₀ z H
    (fun x X=>(geom x X).1) (fun x X=>(geom x X).2.1) (fun x X=>(geom x X).2.2)
    hc QC nn ?_
  intro x X
  rw [←actualGraph_same_native_and_intrinsic_laplacian h q x (geom x X).2.1
    (fun i j=>((H i j).contDiffAt (ho.mem_nhds X)).differentiableAt (by simp))
    ((ho.eventually_mem X).mono (fun y Y=>(geom y Y).1))
    (fun i=>((V i).contDiffAt (ho.mem_nhds X)).differentiableAt (by simp)),
    E x X,mul_comm]

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_same_tilted_spacelike_Gram_normalizes
#print axioms EMClassification.Tod4.actualGraph_same_tilted_signed_lapse_vanishes_by_actual_written_Jacobi