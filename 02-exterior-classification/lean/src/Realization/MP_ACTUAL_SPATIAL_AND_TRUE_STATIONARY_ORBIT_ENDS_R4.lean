import TOD2_REALIZATION_ACTUAL_TOPOLOGICAL_ENDS_NATIVE_HOMEOMORPH_R2
import TOD2_REALIZATION_ACTUAL_MP_CARTESIAN_LABELLED_ENDS_R6
import TOD2_REALIZATION_ACTUAL_STATIONARY_PRODUCT_ORBIT_HOMEOMORPH_R4
import TOD2_REALIZATION_MP_ACTUAL_ORIGINAL_NATIVE_STATIONARY_CARTESIAN_PRODUCT

/-! Exact upper and puncture ends on the literal same MP spatial
points and hence on the actual stationary orbit quotient. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace ConverseGlue
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1120000
variable {k:ℕ}

def mpOriginalFullSpatialLinearEuclidean : Spatial ≃ₗ[ℝ] SpaceModel where
  toFun x:=WithLp.toLp 2 x
  invFun x:=WithLp.ofLp x
  left_inv _:=rfl
  right_inv _:=rfl
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

def mpOriginalFullSpatialCLE : Spatial ≃L[ℝ] SpaceModel :=
  mpOriginalFullSpatialLinearEuclidean.toContinuousLinearEquiv

def mpOriginalExteriorSameSpatialPuncturesHomeomorph (P:MPCenters k) :
    P.Exterior ≃ₜ ActualMPOriginalCartesianPunctures (mpOriginalFullSpatialCLE∘P.center) where
  toFun x:=⟨mpOriginalFullSpatialCLE x.val,fun i H=>x.property i (mpOriginalFullSpatialCLE.injective H)⟩
  invFun x:=⟨mpOriginalFullSpatialCLE.symm x.val,fun i H=>x.property i (by
    exact (mpOriginalFullSpatialCLE.apply_symm_apply x.val).symm.trans
      (congrArg (fun z:Spatial=>mpOriginalFullSpatialCLE z) H))⟩
  left_inv x:=Subtype.ext (mpOriginalFullSpatialCLE.symm_apply_apply x.val)
  right_inv x:=Subtype.ext (mpOriginalFullSpatialCLE.apply_symm_apply x.val)
  continuous_toFun:=(mpOriginalFullSpatialCLE.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun:=(mpOriginalFullSpatialCLE.symm.continuous.comp continuous_subtype_val).subtype_mk _

private theorem actual_mp_euclidean_finite_distinct_points_have_uniform_separation
    (c:Fin k→SpaceModel) (inj:Injective c) :
    ∃δ>0,∀i j:Fin k,i≠j→2*δ<‖c i-c j‖ := by
  classical
  let q:=fun i j:Fin k=>if i=j then 0 else ‖c i-c j‖⁻¹
  let w:=∑i:Fin k,∑j:Fin k,q i j
  let δ:=(w+1)⁻¹/3
  have q0 (i j:Fin k):0≤q i j := by
    unfold q
    split
    · exact le_rfl
    · exact inv_nonneg.mpr (norm_nonneg _)
  have c0 : 0≤w:=Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>q0 i j))
  have c1 : 0<w+1:=by linarith only [c0]
  refine ⟨δ,div_pos (inv_pos.mpr c1) (by norm_num),?_⟩
  intro i j J
  have d : 0<‖c i-c j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun e=>J (inj e)))
  have small : q i j≤w:=
    (Finset.single_le_sum (f:=fun j=>q i j) (fun j _=>q0 i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f:=fun i=>∑j,q i j)
        (fun i _=>Finset.sum_nonneg (fun j _=>q0 i j)) (Finset.mem_univ i))
  have qIJ : q i j=‖c i-c j‖⁻¹ := ite_eq_right J
  have D : (w+1)⁻¹<‖c i-c j‖ := by
    have E : ‖c i-c j‖⁻¹<w+1 := by rw [←qIJ];linarith only [small]
    have Le : 1/‖c i-c j‖<w+1:=by rwa [one_div]
    have L := (div_lt_iff₀ d).mp Le
    rw [←one_div]
    exact (div_lt_iff₀ c1).mpr (by simpa only [mul_comm] using L)
  have comp : 2*δ≤(w+1)⁻¹ := by
    dsimp only [δ]
    linarith only [(inv_pos.mpr c1).le]
  exact comp.trans_lt D

theorem mp_actual_original_same_spatial_puncture_ends (P:MPCenters k) :
    Nonempty (Option (Fin k)≃TopologicalEnd P.Exterior) := by
  let c:=mpOriginalFullSpatialCLE∘P.center
  have inj : Injective c:=mpOriginalFullSpatialCLE.injective.comp (fun _ _ e=>P.distinct e)
  obtain ⟨d,d0,Sep⟩:=actual_mp_euclidean_finite_distinct_points_have_uniform_separation c inj
  let R:=1+∑i:Fin k,(‖c i‖+d)
  have NN (i:Fin k):0≤‖c i‖+d:=add_nonneg (norm_nonneg _) d0.le
  have R0:0≤R:=add_nonneg zero_le_one (Finset.sum_nonneg (fun i _=>NN i))
  have rf (i:Fin k):‖c i‖+d≤R := by
    have H:=Finset.single_le_sum (f:=fun i:Fin k=>‖c i‖+d) (fun i _=>NN i) (Finset.mem_univ i)
    dsimp [R]
    linarith only [H]
  obtain ⟨J,_⟩:=actual_original_punctured_Cartesian_cut_has_exactly_original_labelled_ends c R d R0 d0 rf
    (fun i j H=>by rw [dist_eq_norm];exact (Sep i j H).le)
  exact ⟨J.trans (actualOriginalTopologicalEndsEquivOfNativeHomeo
    (mpOriginalExteriorSameSpatialPuncturesHomeomorph P).symm)⟩

theorem mp_actual_original_stationary_quotient_has_exact_finite_puncture_ends
    {M:Type*} [TopologicalSpace M] (P:MPCenters k) (φ:StationaryFlow M) (D:Set M)
    (e:(ℝ×P.Exterior)≃ₜD)
    (A:∀(t:ℝ) (x:ℝ×P.Exterior),φ.eval t (e x).val=(e (t+x.1,x.2)).val) :
    Nonempty (Option (Fin k)≃TopologicalEnd (OrbitSpace φ D)) := by
  obtain ⟨J⟩:=P.mp_actual_original_same_spatial_puncture_ends
  exact ⟨J.trans (actualOriginalTopologicalEndsEquivOfNativeHomeo
    (actualOriginalStationaryProductOrbitHomeomorph φ D e A).symm)⟩

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mpOriginalExteriorSameSpatialPuncturesHomeomorph
#print axioms EMClassification.MPCenters.mp_actual_original_same_spatial_puncture_ends
#print axioms EMClassification.MPCenters.mp_actual_original_stationary_quotient_has_exact_finite_puncture_ends
