import TOD2_REALIZATION_MP_ACTUAL_EUCLIDEAN_H_SQUARED_AF_FALLOFF_R6
import TOD2_REALIZATION_ACTUAL_FAR_OPEN_CUT_ORIGINAL_END_ASSEMBLY_R3

/-! Promote the actual MP pointwise induced tensors to the original
AF statement with their actual full derivatives on every far Euclidean
direction. The whole derivative neighborhood remains on this end. -/
namespace EMClassification.MPCenters
open Set Filter Function Topology ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1340000
variable {k:ℕ}

theorem original_mp_actual_affalloff_from_same_conformal_ends
    (P:MPCenters k) (R:ℝ) (R₀:max 1 P.mpActualEuclideanTailThreshold≤R)
    (h K:SpatialCov2)
    (A:∀x:SpaceModel,R<‖x‖→∀i j:Ix3,
      h x i j=(if i=j then (P.actualMPAmbientH (WithLp.ofLp x))^2 else 0)∧K x i j=0) :
    AFFalloff R 1 h K := by
  let d:=fun x:SpaceModel=>(P.actualMPAmbientH (WithLp.ofLp x))^2-1
  have F : DerivativeFalloff R 1 2 d:=by
    obtain ⟨C,C₀,V⟩:=mp_actual_same_euclidean_ambient_conformal_deviation_is_O₂ P
    exact ⟨C,C₀,fun x X j J=>V x (R₀.trans_lt X) j J⟩
  have O : IsOpen {x:SpaceModel|R<‖x‖}:=isOpen_lt continuous_const continuous_norm
  have J (a b:SpaceModel→ℝ) (x:SpaceModel) (e:a=ᶠ[𝓝 x] b) (n:ℕ) :
      iteratedFDeriv ℝ n a x=iteratedFDeriv ℝ n b x := by
    have V : a=ᶠ[𝓝[(univ:Set SpaceModel)] x] b:=by simpa only [nhdsWithin_univ] using e
    simpa only [iteratedFDerivWithin_univ] using (V.iteratedFDerivWithin_eq (𝕜:=ℝ) e.eq_of_nhds n)
  have zeroD (α:ℝ) (n:ℕ) : DerivativeFalloff R α n (fun _=>0):=by
    refine ⟨1,one_pos,fun x X m M=>?_⟩
    rw [iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
    have L : 0≤‖x‖ ^ (-α-(m:ℝ)):=Real.rpow_nonneg (norm_nonneg _) _
    exact mul_nonneg zero_le_one L
  have tr (α:ℝ) (n:ℕ) (f g:SpaceModel→ℝ)
      (H:EqOn f g {x:SpaceModel|R<‖x‖}) (D:DerivativeFalloff R α n g) :
      DerivativeFalloff R α n f := by
    obtain ⟨C,C₀,Z⟩:=D
    refine ⟨C,C₀,fun x X j jn=>?_⟩
    rw [J f g x (Filter.mem_of_superset (O.mem_nhds X) H) j]
    exact Z x X j jn
  refine ⟨one_pos,?_,?_⟩
  · intro i j
    by_cases e:i=j
    · subst j
      apply tr 1 2 _ d _ F
      intro x X
      simpa only [d,ite_true] using congrArg (fun t:ℝ=>t-1) (A x X i i).1
    · apply tr 1 2 _ (fun _=>0) _ (zeroD 1 2)
      intro x X
      simpa only [ite_eq_right e,sub_zero] using (A x X i j).1
  · intro i j
    exact tr _ 1 _ (fun _=>0) (fun x X=>(A x X i j).2) (zeroD _ 1)

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.original_mp_actual_affalloff_from_same_conformal_ends
