import TOD2_FORWARD_KN_ACTUAL_THE_PHYSICAL_ELECTRIC_ENERGY_IS_ONE_GLOBAL_INVERSE_MASS_SQUARED_ON_THE_WHOLE_TRUE_ATLAS_AND_BUILDS_ITS_SINGLE_RAW_ROUND_DEVELOPMENT_M57
import TOD2_FORWARD_KN_ACTUAL_THE_COMPLETE_ROUND_ORBIT_FROM_THE_UNSCALED_FIELDS_HAS_ONE_ORIGINAL_INNER_END_AND_ONE_REGISTERED_LOGARITHMIC_PRODUCT_WITHOUT_ANY_FAR_OR_INNER_FRAME_OR_GIVEN_NONEMPTY_INDEX_M73
import integration_tod3.RecoveryActualOriginalBetaFromPhysicalChartAndOuterMonopole

/-! The end count is topological and does not need the numerical ADM normalization of the length of the electric field. With a parallel scalar and an unbounded original p the intrinsic electric norm is automatically a strictly positive constant. It fixes a temporary radius scale for the very same development. The genuine exhaustion then proves there is exactly one inner label and a round shell, before the numerical scale is identified by the measured ADM end. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric SpinClifford PairedGeometry Tod4 RestHarmonic
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10500000

theorem kn_actual_a_parallel_original_electric_potential_and_its_unbounded_far_value_determine_the_positive_intrinsic_radius_and_unique_genuine_inner_end_without_any_cartesian_or_angular_normalization_of_the_end
    {B I:Type*} [TopologicalSpace B] [T2Space B] [PreconnectedSpace B] [Fintype I]
    (A:ActualSpatialMetricAtlas B) (b:B) (p N:B→ℝ) (d:ℝ) (dn:0≤d)
    (pp:∀x,0<p x) (np:∀x,0<N x) (sq:∀x,p x^2-N x^2=d^2)
    (pc:Continuous p) (nc:Continuous N) (unbounded:∀v:ℝ,∃x,v<p x)
    (T:I→ℕ→Set B) (O:ℕ→Set B) (td:∀i,Antitone (T i)) (od:Antitone O)
    (opened:∀i n,IsOpen (T i n)) (lives:∀i n,(T i n).Nonempty)
    (dis:∀i j,i≠j→∀n,Disjoint (T i n) (T j n)) (core:∀n,IsCompact ((⋃i,T i n)∪O n)ᶜ)
    (low:∀i (ε:ℝ),0<ε→∃n,∀x∈T i n,N x<ε) (high:∀k:ℝ,∃n,∀x∈O n,k<p x)
    (Y:B→SpaceModel) (yl:IsLocalHomeomorph Y):
    let u:=fun x=>Real.log (p x+N x)
    (∀q,ContDiffOn ℝ ∞ (u∘(A.chart q).symm) (A.chart q).target) →
    (∀q z,z∈(A.chart q).target→∀i j,A.metric q z i j=A.metric q z j i) →
    (∀q z,z∈(A.chart q).target→∀v:Tangent,v≠0→0<spinPhysicalQuadratic (A.metric q z) v) →
    (∀q z,z∈(A.chart q).target→ContDiffAt ℝ ∞ (Y∘(A.chart q).symm) z ∧
      (actualNativeSpatialJacobian (Y∘(A.chart q).symm) z).transpose*actualNativeSpatialJacobian (Y∘(A.chart q).symm) z=(Real.exp (u ((A.chart q).symm z)))^2 • A.metric q z) →
    (∀q z,z∈(A.chart q).target→actualRecoveryCovariantHessian (A.metric q) (u∘(A.chart q).symm) z=0) →
    (∃! _i:I,True) ∧ ∃ (μ:ℝ) (c:SpaceModel),0<μ ∧
      (∀q z,z∈(A.chart q).target→
        (∑j:Ix3,normCutSpatialPartial (u∘(A.chart q).symm) z j*actualRecoveryGradient (A.metric q) (u∘(A.chart q).symm) z j)=μ⁻¹^2) ∧
      (∀x,dist (Y x) c=μ*(p x+N x)) ∧
      (∃V:B≃ₜactualRecoveryRadialExterior c (μ*d),∀x,(V x).val=Y x) ∧
      ∃L:B≃ₜactualRecoveryLogRadiusInterval (actualRoundInnerRadius d)×GraphUnitSphere,
        ∀x,(L x).1.val=u x-Real.log (actualRoundLapseScale d) ∧
          (L x).2.val=Real.exp (-(L x).1.val) • ((μ*actualRoundLapseScale d)⁻¹ • (Y x-c)):=by
  intro u us sy hp dev zero
  let W:=actualRecoveryElectricNormSquared (A.metric b) (u∘(A.chart b).symm) (A.chart b b)
  have anchor:Tendsto (fun _n:ℕ=>actualRecoveryElectricNormSquared (A.metric b) (u∘(A.chart b).symm) (A.chart b b)) atTop (𝓝 W):=tendsto_const_nhds
  have priced:=kn_actual_the_original_connected_atlas_has_exactly_the_boundary_value_of_the_true_electric_energy_in_every_room A u W us sy hp zero (fun _=>b) anchor
  have positive:0<W:=by
    by_contra! npos
    have df(q y)(hy:y∈(A.chart q).target):HasFDerivAt (u∘(A.chart q).symm) (0:SpaceModel→L[ℝ]ℝ) y:=by
      let h:=A.metric q
      let v:=u∘(A.chart q).symm
      let g:=actualRecoveryGradient h v y
      let e:=actualRecoveryLogDifferentialAxis v y
      have solve:(h y)*ᵥ g=e:=by
        change (h y)*ᵥ ((h y)⁻¹ *ᵥ e)=e
        rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (actual_native_spin_h_det_unit (h y) (sy q y hy) (hp q y hy)),Matrix.one_mulVec]
      have law:spinPhysicalQuadratic (h y) g=W:=by
        calc
          _=(∑i:Ix3,((h y)*ᵥ g) i*g i):=by
            simp only [spinPhysicalQuadratic,Matrix.mulVec,dotProduct,Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            ring
          _=∑i:Ix3,e i*g i:=by rw [solve]
          _=W:=(priced q y hy).1
      have gz:g=0:=by
        by_contra gn
        exact (not_lt_of_ge npos) (law ▸ hp q y hy g gn)
      have e0:e=0:=by rw [←solve,gz,Matrix.mulVec_zero]
      have axes(i:Ix3):fderiv ℝ v y (endUnitAxis i)=0:=congrFun e0 i
      have fd:fderiv ℝ v y=0:=by
        ext w
        change fderiv ℝ v y w=0
        rw [←sum_smul_endUnitAxis w,map_sum]
        simp only [map_smul,axes,smul_zero,Finset.sum_const_zero]
      exact fd ▸ (((us q).contDiffAt ((A.chart q).open_target.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    have constant:=actual_recovery_zero_differential_of_normed_potential_on_connected_section A univ isOpen_univ isPreconnected_univ u (fun q y hy=>df q y hy.1)
    obtain ⟨q,hq⟩:=unbounded (Real.exp (u b))
    have highValue:Real.exp (u b)=p q+N q:=(congrArg Real.exp (constant b (mem_univ _) q (mem_univ _))).trans (Real.exp_log (add_pos (pp q) (np q)))
    linarith only [hq,highValue,np q]
  let μ:ℝ:=(Real.sqrt W)⁻¹
  have mp:0<μ:=inv_pos.mpr (Real.sqrt_pos.mpr positive)
  have unit:μ⁻¹^2=W:=by change ((Real.sqrt W)⁻¹)⁻¹^2=W;rw [inv_inv,Real.sq_sqrt positive.le]
  have price(q z)(hz:z∈(A.chart q).target):
      (∑i:Ix3,normCutSpatialPartial (u∘(A.chart q).symm) z i*actualRecoveryGradient (A.metric q) (u∘(A.chart q).symm) z i)=μ⁻¹^2 ∧
      ∀i k,actualRecoveryWrittenCovariant (A.metric q) (actualRecoveryGradient (A.metric q) (u∘(A.chart q).symm)) z i k=0:=by
    rw [unit];exact priced q z hz
  let l:=fun x=>Real.exp (u x)
  have du (q:B) (z:SpaceModel) (hz:z∈(A.chart q).target):DifferentiableAt ℝ (u∘(A.chart q).symm) z:=
    ((us q).contDiffAt ((A.chart q).open_target.mem_nhds hz)).differentiableAt (by simp)
  have logE (q:B) (z:SpaceModel) (hz:z∈(A.chart q).target):
      nativeSpinConformalLogDifferential (l∘(A.chart q).symm) z=fun j=>normCutSpatialPartial (u∘(A.chart q).symm) z j:=
    actual_native_exp_log_differential _ _ (du q z hz)
  have w (q:B) (z:SpaceModel) (hz:z∈(A.chart q).target):
      actualRecoveryLogVector (A.metric q) (l∘(A.chart q).symm) z=actualRecoveryGradient (A.metric q) (u∘(A.chart q).symm) z:=by
    unfold actualRecoveryLogVector
    rw [logE q z hz]
    rfl
  have wd (q:B) (z:SpaceModel) (hz:z∈(A.chart q).target) (i k:Ix3):
      actualRecoveryWrittenCovariant (A.metric q) (actualRecoveryLogVector (A.metric q) (l∘(A.chart q).symm)) z i k=0:=by
    have eq:(fun y=>actualRecoveryLogVector (A.metric q) (l∘(A.chart q).symm) y k)=ᶠ[𝓝 z]
        (fun y=>actualRecoveryGradient (A.metric q) (u∘(A.chart q).symm) y k):=
      ((A.chart q).open_target.eventually_mem hz).mono (fun y hy=>congrFun (w q y hy) k)
    have h:=(price q z hz).2 i k
    unfold actualRecoveryWrittenCovariant normCutSpatialPartial at h ⊢
    rw [eq.fderiv_eq,w q z hz]
    exact h
  obtain ⟨c,_,rad⟩:=kn_actual_the_one_dimensional_ADM_mass_in_the_unscaled_original_Atlas_fixes_the_same_global_developing_center_and_the_radius_mu_times_l A l Y b μ mp
    (fun x=>Real.exp_pos (u x)) (fun q=>(us q).exp.of_le (by norm_num))
    (fun q z hz=>((dev q z hz).1.of_le (by norm_num)).contDiffWithinAt) sy hp
    (fun q z hz=>by rw [logE q z hz,w q z hz];exact (price q z hz).1) wd (fun q z hz=>(dev q z hz).2)
  have r(x:B):dist (Y x) c=μ*(p x+N x):=(rad x).trans (congrArg (fun w:ℝ=>μ*w) (Real.exp_log (add_pos (pp x) (np x))))
  obtain ⟨cover,one,L,label⟩:=kn_actual_the_raw_round_section_with_its_true_finite_end_exhaustion_produces_the_whole_mass_shell_its_only_inner_label_and_its_registered_logarithmic_product_without_postulating_any_global_developing_chart b Y yl c μ d mp dn p N pc nc pp np sq r T O td od opened lives dis core low high
  exact ⟨one,μ,c,mp,fun q z hz=>(price q z hz).1,r,cover,L,label⟩

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_a_parallel_original_electric_potential_and_its_unbounded_far_value_determine_the_positive_intrinsic_radius_and_unique_genuine_inner_end_without_any_cartesian_or_angular_normalization_of_the_end
