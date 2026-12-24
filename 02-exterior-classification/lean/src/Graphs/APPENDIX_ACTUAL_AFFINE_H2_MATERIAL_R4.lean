import TOD4_GRAPH_APPENDIX_ACTUAL_AFFINE_H2_LOCAL_R4
import TOD4_GRAPH_APPENDIX_ACTUAL_MATERIAL_C1_H2_READ
import TOD4_HORIZON_ACTUAL_AFFINE_NONDERIV_SOURCE_R3

/-! From the actual affine derivative row, give one physical
ball with all real H² slots and the same local a.e.
nondivergence equation. The test section is unchanged. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory Metric Matrix TopologicalSpace
open EMClassification.Tod3.SpinWeak
open scoped Topology BigOperators ContDiff ENNReal
noncomputable section

set_option maxHeartbeats 1400000 in
theorem actualGraph_affine_true_local_H2_nonderiv
    (z : SpaceModel) (d ell : ℝ) (hd : 0<d) (he : 0<ell)
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (C : Ix3→SpaceModel→ℝ) (u : SpaceModel→ℝ)
    (a : ∀ i j,ContDiffOn ℝ 1 (fun y=>A y i j) (ball z (2*d)))
    (c : ∀ i,ContDiffOn ℝ 1 (C i) (ball z (2*d)))
    (uC : ContDiffOn ℝ 1 u (ball z (2*d)))
    (E : ∀ x∈closedBall z d,∀ v : SpaceModel,ell*‖v‖^2≤
      ∑ i : Ix3,(∑ j : Ix3,A x i j*v j)*v i)
    (weak : ∀ φ : SpaceModel→ℝ,SmoothLocalTest ⟨ball z d,isOpen_ball⟩ φ→
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>actualGraphOriginalAffineRow A C u i y)
        (fun _=>0) φ x)=0) :
    ∃ R>0,R≤d ∧
      let Ω : Opens SpaceModel := ⟨ball z R,isOpen_ball⟩
      let μ := (volume : Measure SpaceModel).restrict Ω
      let v := fun j=>actualGraphAxisDerivative j u
      ∃ W : Ix3→Ix3→SpaceModel→ℝ, (∀ i j,MemLp (W i j) 2 μ) ∧
      (∀ j,TestedWeakDerivative volume Ω (endUnitAxis j) u (v j)) ∧
      (∀ i j,TestedWeakDerivative volume Ω (endUnitAxis i) (v j) (W i j)) ∧
      ∀ᵐ x ∂μ,actualNewtonMatrixContraction A (fun y i j=>W i j y) x=
        actualGraphAffineSlopeSource A C v x := by
  obtain ⟨s,hs,_,Ww,Ww'⟩ := actualGraph_local_affine_original_graph_C1_H2 z d ell hd he A C u a c uC E weak
  let O : Opens SpaceModel := ⟨ball z (s/8),isOpen_ball⟩
  let T := min (s/16) (d/2)
  have hT : 0<T := lt_min (by positivity) (half_pos hd)
  have Ts : T<s/8 := (min_le_left _ _).trans_lt (by linarith only [hs])
  have Td : T<d := (min_le_right _ _).trans_lt (half_lt_self hd)
  let Ω : Opens SpaceModel := ⟨ball z T,isOpen_ball⟩
  let r := T/2
  let O₀ : Opens SpaceModel := ⟨ball z r,isOpen_ball⟩
  let v := fun j=>actualGraphAxisDerivative j u
  let W := fun i j x=>Ww i j x
  have ΩO : (Ω : Set SpaceModel)⊆O := ball_subset_ball Ts.le
  have Ωd : (Ω : Set SpaceModel)⊆ball z d := ball_subset_ball Td.le
  have Ωb : (Ω : Set SpaceModel)⊆ball z (2*d) := Ωd.trans (ball_subset_ball (by linarith only [hd]))
  have KO : closedBall z T⊆O := closedBall_subset_ball Ts
  have Kb : closedBall z T⊆ball z (2*d) :=
    closedBall_subset_ball (Td.trans (by linarith only [hd]))
  have u₁ : ContDiffOn ℝ 1 u Ω := uC.mono Ωb
  have vC (j : Ix3) : ContinuousOn (v j) (ball z (2*d)) :=
    (actualGraph_axis_derivative_local_regular (ball z (2*d)) isOpen_ball j u 0 uC).continuousOn
  have vI (j : Ix3) : IntegrableOn (v j) (closedBall z T) volume :=
    ((vC j).mono Kb).integrableOn_compact (isCompact_closedBall _ _)
  let _ : IsFiniteMeasure ((volume : Measure SpaceModel).restrict O) :=
    actualGraph_ball_has_finite_native_restriction z (s/8)
  have Wi (i j : Ix3) : IntegrableOn (W i j) (closedBall z T) volume :=
    (show IntegrableOn (W i j) O volume from
      (Lp.memLp (Ww i j)).integrable (by norm_num : (1:ℝ≥0∞)≤2)).mono_set KO
  have Uv (j : Ix3) : TestedWeakDerivative volume Ω (endUnitAxis j) u (v j) := by
    intro φ hφ
    have I := actualGraph_integrate_smooth_flux_on_test Ω (endUnitAxis j) u φ hφ u₁
    change (∫ x,φ x*v j x)+(∫ x,chartDirectional (endUnitAxis j) φ x*u x)=0 at I
    change (∫ x,φ x*v j x)=-(∫ x,chartDirectional (endUnitAxis j) φ x*u x)
    linarith only [I]
  have Vw (i j : Ix3) : TestedWeakDerivative volume Ω (endUnitAxis i) (v j) (W i j) := by
    intro φ hφ
    have tests : SmoothLocalTest O φ := ⟨hφ.1,hφ.2.1,hφ.2.2.trans ΩO⟩
    rw [←tested_integral_restrict_to_chart tests (W i j)]
    exact Ww' i j φ tests
  have Q (φ : SpaceModel→ℝ) (hφ : SmoothLocalTest Ω φ) :
      (∫ x,stationaryGraphWeakIntegrand (fun y i=>(∑ j : Ix3,A y i j*v j y)+C i y)
        (fun _=>0) φ x)=0 :=
    weak φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans Ωd⟩
  have s₀ : (O₀ : Set SpaceModel)⊆Ω := ball_subset_ball (half_le_self hT.le)
  have sO : (O₀ : Set SpaceModel)⊆O := s₀.trans ΩO
  refine ⟨r,half_pos hT,(half_le_self hT.le).trans Td.le,W,
    fun i j=>(Lp.memLp (Ww i j)).mono_measure (Measure.restrict_mono sO le_rfl),
    fun i φ hφ=>Uv i φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans s₀⟩,
    fun i j φ hφ=>Vw i j φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans s₀⟩,?_⟩
  exact actualGraph_actual_affine_slope_nondivergence z r T (half_lt_self hT) v W A C
    vI Wi (fun i=>(vC i).mono Ωb) (fun i j=>(a i j).mono Ωb) (fun i=>(c i).mono Ωb) Vw Q

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualGraph_affine_true_local_H2_nonderiv