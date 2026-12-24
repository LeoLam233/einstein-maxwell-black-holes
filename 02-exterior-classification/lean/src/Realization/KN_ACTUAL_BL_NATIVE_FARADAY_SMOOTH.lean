import TOD2_REALIZATION_KN_ACTUAL_BL_NATIVE_FARADAY_R2
import TOD2_REALIZATION_ACTUAL_CHART_SMOOTH_SCALAR_AND_DIFFERENTIAL_R2

/-! Smoothness of the true global dyonic Faraday tensor, including
every polar chart of the published atlas. The two signed charges
multiply exact rational functions and original sphere derivatives. -/
namespace EMClassification.KNConverse
open Set Function
open scoped Manifold ContDiff Topology
noncomputable section
set_option autoImplicit false

theorem kn_native_dyonic_bilinear_uses_only_smooth_scalar_rows
    (a Qe Qm:ℝ) (z:SpaceTimeModel) (r:SpaceTimeModel→ℝ)
    (n:Fin 3→SpaceTimeModel→ℝ) (t τ p q:SpaceTimeModel→ℝ)
    (u v:Fin 3→SpaceTimeModel→ℝ)
    (R:ContDiffAt ℝ ∞ r z) (N:∀i,ContDiffAt ℝ ∞ (n i) z)
    (T:ContDiffAt ℝ ∞ t z) (D:ContDiffAt ℝ ∞ τ z)
    (P:ContDiffAt ℝ ∞ p z) (Q:ContDiffAt ℝ ∞ q z)
    (U:∀i,ContDiffAt ℝ ∞ (u i) z) (V:∀i,ContDiffAt ℝ ∞ (v i) z)
    (r0:0<r z) :
    ContDiffAt ℝ ∞ (fun x=>knNativeDyonicPencil a (r x) Qe Qm (fun i=>n i x)
      ((t x,p x),fun i=>u i x) ((τ x,q x),fun i=>v i x)) z := by
  have s0 : (r z)^2+a^2*(n 2 z)^2≠0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos r0) (mul_nonneg (sq_nonneg _) (sq_nonneg _))).ne'
  have s2 : ((r z)^2+a^2*(n 2 z)^2)^2≠0 := pow_ne_zero _ s0
  simp [knNativeDyonicPencil,knNativeElectricPencil,knNativeMagneticPencil,
    knNativeElectricWeightDerivative,knNativeMagneticWeightDerivative,knNativeEtaExteriorDerivative,
    knNativeSphereArea,knNativeSigma,kn_same_native_wedge_true_evaluation,
    knActualVelocityEta,knActualVelocityTime,knActualVelocityRadius,knActualVelocitySphere,
    knActualVelocityAzimuth,smul_eq_mul]
  fun_prop (disch := assumption)

theorem kn_actual_original_BL_native_faraday_is_smooth
    (P:Parameters) [ChartedSpace SpaceTimeModel (KNExteriorCarrier P)]
    [IsManifold STModel ∞ (KNExteriorCarrier P)]
    (C:∀i:Fin 5,ContMDiff STModel RModel ∞ (knExteriorGenuineObservations P i))
    (Qe Qm:ℝ) : SmoothTwoTensor (knActualNativeBLFaraday P Qe Qm) := by
  intro p e u v
  let J:=knExteriorGenuineObservations P
  let f:=fun i:Fin 5=>J i∘e.symm
  let L:=fun (i:Fin 5) (w:SpaceTimeModel) (z:SpaceTimeModel)=>fderiv ℝ (f i) z w
  have H (i:Fin 5) (z:SpaceTimeModel) (w:SpaceTimeModel) (Z:z∈e.target) :=
    actual_native_scalar_observable_and_directional_derivative_in_chart (J i) (C i) p z w Z
  let o:=fun z=>knNativeDyonicPencil P.spin (f 1 z) Qe Qm (fun i=>f i.succ.succ z)
    ((L 0 u z,L 1 u z),fun i=>L i.succ.succ u z) ((L 0 v z,L 1 v z),fun i=>L i.succ.succ v z)
  have S : ContDiffOn ℝ ∞ o e.target := by
    intro z Z
    have rr : 0<f 1 z := by
      change 0<(e.symm z).2.1.val
      exact (kn_original_bl_exterior_positivity_and_radial_cap P _
        0 (e.symm z).2.1.property le_rfl (by norm_num)).1
    exact (kn_native_dyonic_bilinear_uses_only_smooth_scalar_rows P.spin Qe Qm z (f 1)
      (fun i=>f i.succ.succ) (L 0 u) (L 0 v) (L 1 u) (L 1 v)
      (fun i=>L i.succ.succ u) (fun i=>L i.succ.succ v)
      (H 1 z u Z).1 (fun i=>(H i.succ.succ z u Z).1)
      (H 0 z u Z).2.1 (H 0 z v Z).2.1 (H 1 z u Z).2.1 (H 1 z v Z).2.1
      (fun i=>(H i.succ.succ z u Z).2.1) (fun i=>(H i.succ.succ z v Z).2.1) rr).contDiffWithinAt
  apply S.congr
  intro z Z
  let x:=e.symm z
  let j:=mfderiv STModel STModel e.symm z
  have E (w:SpaceTimeModel) : knActualNativeBLVelocity P x (j w)=
      ((L 0 w z,L 1 w z),fun i=>L i.succ.succ w z) :=
    Prod.ext (Prod.ext (H 0 z w Z).2.2.symm (H 1 z w Z).2.2.symm)
      (funext fun i=>(H i.succ.succ z w Z).2.2.symm)
  change knActualNativeBLFaraday P Qe Qm x (j u) (j v)=o z
  rw [kn_actual_native_BL_Faraday_exact_same_g_differentials,E,E]
  rfl

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_native_dyonic_bilinear_uses_only_smooth_scalar_rows
#print axioms EMClassification.KNConverse.kn_actual_original_BL_native_faraday_is_smooth
