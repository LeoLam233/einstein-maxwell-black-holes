import TOD4_S1_ACTUAL_TEMPORAL_NATIVE_AUXILIARY_RADIAL_BUMP_R4

open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff ENNReal
namespace EMClassification.Tod4
noncomputable section

/-- A single radial profile for a finite family of actual coordinate rooms,
each with its own support radius and auxiliary metric expression. The
profile is chosen after all radii, not once per coordinate patch. -/
theorem actualS1_finite_native_rooms_one_radial_bump
    {ι : Type*} (F : Finset ι) (G : ι→Cov2) (O K : ι→Set SpaceTimeModel)
    (ε : ι→ℝ) (ε0 : ∀ i∈F,0<ε i)
    (openO : ∀ i∈F,IsOpen (O i))
    (compactK : ∀ i∈F,IsCompact (K i)) (inside : ∀ i∈F,K i⊆O i)
    (gs : ∀ i∈F,∀ a b,ContDiffOn ℝ ∞ (fun x=>G i x a b) (O i))
    (gd : ∀ i∈F,∀ x∈O i,(G i x).det≠0)
    (bc : ∀ i∈F,ContinuousOn (chartB (G i)) (O i))
    (pos : ∀ i∈F,∀ x∈O i,∀ u≠(0:SpaceTimeModel),0<chartB (G i) x u u) :
    ∃ ψ : ℝ→ℝ,ContDiff ℝ ∞ ψ ∧ (∀ t,0≤ψ t) ∧ ψ 0=1 ∧
      ∀ i∈F,ContDiffOn ℝ ∞ (actualS1MetricRadialDensity (G i) ψ) (O i×ˢuniv) ∧
        ∀ x∈K i,
          (∀ v : SpaceTimeModel,ε i<‖v‖→actualS1MetricRadialDensity (G i) ψ (x,v)=0) ∧
          Integrable (fun v=>actualS1MetricRadialDensity (G i) ψ (x,v)) volume ∧
          0<∫ v,actualS1MetricRadialDensity (G i) ψ (x,v) := by
  classical
  have h (i : ι) (I : i∈F) := actualS1_auxiliary_physical_metric_compact_uniform_coercive
    (G i) (O i) (K i) (compactK i I) (inside i I) (bc i I) (pos i I)
  let κ (i : ι) := if I : i∈F then Classical.choose (h i I) else 1
  have hp (i : ι) (I : i∈F) : 0<κ i ∧ ∀ x∈K i,∀ v : SpaceTimeModel,κ i*‖v‖^2≤chartB (G i) x v v := by
    simpa only [κ,dite_eq_left I] using Classical.choose_spec (h i I)
  let A := insert (1:ℝ) (F.image (fun i=>κ i*(ε i)^2))
  have A1 : (1:ℝ)∈A := Finset.mem_insert_self _ _
  have AP (x : ℝ) (X : x∈A) : 0<x := by
    rcases Finset.mem_insert.mp X with rfl|X
    · exact zero_lt_one
    · obtain ⟨i,I,rfl⟩ := Finset.mem_image.mp X
      exact mul_pos (hp i I).1 (sq_pos_of_pos (ε0 i I))
  let a := A.min' ⟨1,A1⟩
  have a0 : 0<a := AP _ (Finset.min'_mem _ _)
  have ab (i : ι) (I : i∈F) : a≤κ i*(ε i)^2 :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ I))
  let ψ : ContDiffBump (0:ℝ) := ⟨a/4,a/2,by linarith only [a0],by linarith only [a0]⟩
  have ψz : ψ 0=1 := ψ.one_of_mem_closedBall (mem_closedBall_self ψ.rIn_pos.le)
  refine ⟨ψ,ψ.contDiff,fun t=>ψ.nonneg,ψz,fun i I=>?_⟩
  let g := G i
  have R := actualS1_original_metric_radial_density_smooth_in_same_chart g (O i) (openO i I)
    (gs i I) (gd i I) ψ ψ.contDiff
  refine ⟨R,fun x X=>?_⟩
  let f := fun v=>actualS1MetricRadialDensity g ψ (x,v)
  have H (v : SpaceTimeModel) (V : ε i<‖v‖) : f v=0 := by
    have b : a≤chartB g x v v := (ab i I).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (ε0 i I).le V.le 2) (hp i I).1.le).trans ((hp i I).2 x X v))
    have B : ψ.rOut≤dist (chartB g x v v) 0 := by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (a0.le.trans b)]
      exact (half_lt_self a0).le.trans b
    change Real.sqrt |(g x).det| * ψ (chartB g x v v)=0
    rw [ψ.zero_of_le_dist B,mul_zero]
  have fc : Continuous f := continuousOn_univ.mp (R.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun v _=>⟨inside i I X,mem_univ v⟩))
  have Kf : HasCompactSupport f := isCompact_closedBall 0 (ε i) |>.of_isClosed_subset (isClosed_tsupport f)
    (closure_minimal (fun v V=>by
      by_contra P
      have T : ε i<‖v‖ := lt_of_not_ge (fun Y=>P (by simpa only [mem_closedBall,dist_zero_right] using Y))
      exact V (H v T)) isClosed_closedBall)
  have F0 : ∀ v,0≤f v := fun _=>mul_nonneg (Real.sqrt_nonneg _) ψ.nonneg
  have z : 0<f 0 := by
    change 0<Real.sqrt |(g x).det| * ψ (chartB g x 0 0)
    rw [show chartB g x 0 0=(0:ℝ) from by simp,ψz,mul_one]
    exact Real.sqrt_pos.mpr (abs_pos.mpr (gd i I x (inside i I X)))
  exact ⟨H,actualS1_native_density_positive_mass_from_same_nonnegative_compact_bump f fc Kf F0 0 z⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_finite_native_rooms_one_radial_bump
