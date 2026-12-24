import integration_tod3.RecoveryActualDevelopingHessian

/-! The genuine Cartesian limit of the developing derivative is
orthogonal because its Gram is the original metric, tending to
the Euclidean matrix. -/
namespace EMClassification.Tod3.Recovery
open Set Filter SpinClifford
open scoped Topology BigOperators
noncomputable section

theorem actual_recovery_pair_unit_euclidean (v : SpaceModel) :
    endMatrixPair (1:SpinRealMatrix) v v=‖v‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  unfold endMatrixPair
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.one_apply,ite_mul,pow_two]

theorem actual_recovery_true_orthogonal_cartesian_limit
    (A : ℝ→SpaceModel→L[ℝ]SpaceModel) (L : SpaceModel→L[ℝ]SpaceModel)
    (h : ℝ→SpinRealMatrix) (a : Tendsto A atTop (𝓝 L))
    (hEnd : ∀ i j,Tendsto (fun s=>h s i j) atTop (𝓝 ((1:SpinRealMatrix) i j)))
    (gram : ∀ᶠ s in atTop,∀ v : SpaceModel,‖A s v‖^2=endMatrixPair (h s) v v) :
    ∃ U : SpaceModel≃ₗᵢ[ℝ]SpaceModel, ∀ v,U v=L v := by
  have exactN (v : SpaceModel) : ‖L v‖=‖v‖ := by
    let ev := ContinuousLinearMap.apply ℝ SpaceModel v
    have J : Tendsto (fun s=>A s v) atTop (𝓝 (L v)) :=
      ev.continuous.continuousAt.tendsto.comp a
    have N := J.norm.pow 2
    have V (i j : Ix3) :
        Tendsto (fun s=>h s i j*v i*v j) atTop (𝓝 ((1:SpinRealMatrix) i j*v i*v j)) :=
      ((hEnd i j).mul_const (v i)).mul_const (v j)
    have G : Tendsto (fun s=>endMatrixPair (h s) v v) atTop
        (𝓝 (endMatrixPair (1:SpinRealMatrix) v v)) := by
      unfold endMatrixPair
      exact tendsto_finsetSum _ (fun i _=>tendsto_finsetSum _ (fun j _=>V i j))
    have result := tendsto_nhds_unique (N.congr' (gram.mono (fun s hs=>(hs v)))) G
    rw [actual_recovery_pair_unit_euclidean v] at result
    nlinarith only [result,norm_nonneg (L v),norm_nonneg v]
  have inj : Function.Injective L := by
    intro v w h
    apply sub_eq_zero.mp
    have N := exactN (v-w)
    rw [map_sub,h,sub_self,norm_zero] at N
    exact norm_eq_zero.mp N.symm
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=L.toLinearMap) rfl).mp inj
  exact ⟨{ toLinearEquiv := LinearEquiv.ofBijective L.toLinearMap ⟨inj,surj⟩
           norm_map' := exactN },fun v=>rfl⟩

#print axioms actual_recovery_pair_unit_euclidean
#print axioms actual_recovery_true_orthogonal_cartesian_limit
end
end EMClassification.Tod3.Recovery
