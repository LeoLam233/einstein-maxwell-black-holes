import C30RTod5ActualActiveCompensatedNegativeTimeEntryPaysTheUnchangedPhysicalAngularPathWithOneCompactToleranceR3

namespace EMClassification.Tod4
open Set Filter Function Topology Matrix ContinuousLinearMap Metric
open Tod3.StationaryTransform Tod3.StationaryRicci Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology Manifold ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false

/-- A uniform directional price reads the *active* metric and the 
actual ray's written differential. For the degenerate end, the 
incoming ray is time minus the original radius times the angular
drift; it is not the zero-angular-slope ray in the corotating chart. -/
theorem c30rTod5_one_compact_original_active_model_direction_pays_its_actual_timelike_stationary_band_velocity_in_the_same_changed_coframe
    {Y:Type*}[TopologicalSpace Y](K:Set Y)(Kc:IsCompact K)
    (N:Y→C30RTod5AnnulusTensor)(V:Y→SpaceTimeModel)
    (Ns:ContinuousOn N K)(Vs:ContinuousOn V K)
    (neg:∀y∈K,actualFillingPair4 (N y) (V y) (V y)<0):
    ∃ η>0,∀y∈K,∀ (G J:C30RTod5AnnulusTensor)(v:SpaceTimeModel)(a:ℝ),
      a≠0→
      actualFillingHeightMatrixApply J (V y)=a • v→
      dist (J.transpose*G*J) (N y)<η→actualFillingPair4 G v v<0 :=by
  let F (p:C30RTod5AnnulusTensor×SpaceTimeModel):ℝ:=actualFillingPair4 p.1 p.2 p.2
  have Fc:Continuous F:=by
    let a(i j:Ix4):C30RTod5AnnulusTensor→L[ℝ]ℝ:=
      (ContinuousLinearMap.proj j:(Ix4→ℝ)→L[ℝ]ℝ).comp (ContinuousLinearMap.proj i)
    let b(i:Ix4):SpaceTimeModel→L[ℝ]ℝ:=PiLp.proj 2 (fun _ : Ix4=>ℝ) i
    unfold F actualFillingPair4
    exact continuous_finset_sum _ (fun i _=>
      (continuous_finset_sum _ (fun j _=>((a i j).continuous.comp continuous_fst).mul ((b j).continuous.comp continuous_snd))).mul
        ((b i).continuous.comp continuous_snd))
  let O:Set (C30RTod5AnnulusTensor×SpaceTimeModel):=F ⁻¹' Iio (0:ℝ)
  let read(y:Y):(C30RTod5AnnulusTensor×SpaceTimeModel):=(N y,V y)
  have Kt:IsCompact (read '' K):=Kc.image_of_continuousOn (Ns.prodMk Vs)
  have sub:read '' K⊆O:=by rintro _ ⟨y,hy,rfl⟩; exact neg y hy
  obtain ⟨η,ep,all⟩:=Kt.exists_thickening_subset_open (isOpen_Iio.preimage Fc) sub
  refine ⟨η,ep,?_⟩
  intro y yK G J v a ha h dist
  have inO:(J.transpose*G*J,V y)∈O:=by
    apply all
    apply ball_subset_thickening (mem_image_of_mem read yK) η
    apply mem_ball.mpr
    rw [Prod.dist_eq,dist_self]
    exact max_lt dist ep
  have val:actualFillingPair4 (J.transpose*G*J) (V y) (V y)<0:=inO
  rw [actualFilling_matrix_pair_same_congruence,h] at val
  have eq:actualFillingPair4 G (a • v) (a • v)=a^2*actualFillingPair4 G v v:=by
    unfold actualFillingPair4
    simp only [PiLp.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [eq] at val
  by_contra! hn
  exact (not_lt_of_ge (mul_nonneg (sq_nonneg a) hn)) val

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_compact_original_active_model_direction_pays_its_actual_timelike_stationary_band_velocity_in_the_same_changed_coframe
