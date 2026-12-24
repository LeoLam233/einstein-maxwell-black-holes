import TOD4_S1_ACTUAL_TEMPORAL_OBSERVER_AUXILIARY_METRIC_PRODUCTION_R4
import TOD4_S1_ACTUAL_TEMPORAL_UNIT_CLOCK_PERSISTS_WIDENING

open Set Filter Function Metric
open scoped Topology
namespace EMClassification.Tod4
noncomputable section

/-- The normalized velocities are globally assembled on a compact
original subset by actual auxiliary normalization of the fixed
Euclidean unit sphere, not by adding a bound on coordinate speed. -/
theorem actualS1_auxiliary_unit_tangents_over_native_compact_are_compact
    (G : Cov2) (O K : Set SpaceTimeModel) (Kc : IsCompact K) (KO : K⊆O)
    (B : ContinuousOn (chartB G) O)
    (pos : ∀ x∈O,∀ u≠(0:SpaceTimeModel),0<chartB G x u u) :
    IsCompact {z : GeodesicState | z.1∈K ∧ chartB G z.1 z.2 z.2=1} := by
  let S := sphere (0:SpaceTimeModel) 1
  let R := K×ˢS
  let n := fun z : GeodesicState=>Real.sqrt (chartB G z.1 z.2 z.2)
  let F := fun z : GeodesicState=>(z.1,(n z)⁻¹ • z.2)
  have Km : IsCompact R := Kc.prod (isCompact_sphere _ _)
  have C : ContinuousOn n R := Real.continuous_sqrt.comp_continuousOn
    (((B.comp continuous_fst.continuousOn (fun _ Z=>KO Z.1)).clm_apply
      continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn)
  have z0 (z : GeodesicState) (Z : z∈R) : z.2≠0 := by
    have U : ‖z.2‖=1 := by simpa only [S,mem_sphere,dist_zero_right] using Z.2
    exact fun Q=>by rw [Q,norm_zero] at U; exact zero_ne_one U
  have n0 (z : GeodesicState) (Z : z∈R) : 0<n z :=
    Real.sqrt_pos.mpr (pos z.1 (KO Z.1) z.2 (z0 z Z))
  have FC : ContinuousOn F R := continuous_fst.continuousOn.prodMk
    ((C.inv₀ (fun z Z=>(n0 z Z).ne')).smul continuous_snd.continuousOn)
  have scl (x u : SpaceTimeModel) (b : ℝ) :
      chartB G x (b • u) (b • u)=b^2*chartB G x u u := by
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    ring
  have exactSet : F '' R={z : GeodesicState | z.1∈K ∧ chartB G z.1 z.2 z.2=1} := by
    ext z
    constructor
    · rintro ⟨u,U,rfl⟩
      refine ⟨U.1,?_⟩
      change chartB G u.1 ((n u)⁻¹ • u.2) ((n u)⁻¹ • u.2)=1
      rw [scl,←Real.sq_sqrt (pos u.1 (KO U.1) u.2 (z0 u U)).le]
      change (n u)⁻¹^2*(n u)^2=1
      rw [inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (n0 u U).ne')]
    · rintro ⟨X,XX⟩
      have U : z.2≠0 := by
        intro E
        rw [E,map_zero] at XX
        exact zero_ne_one XX
      let M := ‖z.2‖
      have M0 : 0<M := norm_pos_iff.mpr U
      let u : GeodesicState := (z.1,M⁻¹ • z.2)
      have T : u∈R := by
        refine ⟨X,?_⟩
        change dist (M⁻¹ • z.2) 0=1
        simp only [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr M0.le)]
        exact inv_mul_cancel₀ M0.ne'
      have P : n u=M⁻¹ := by
        change Real.sqrt (chartB G z.1 (M⁻¹ • z.2) (M⁻¹ • z.2))=M⁻¹
        rw [scl,XX,mul_one,Real.sqrt_sq (inv_nonneg.mpr M0.le)]
      refine ⟨u,T,Prod.ext rfl ?_⟩
      change (n u)⁻¹ • (M⁻¹ • z.2)=z.2
      rw [P,inv_inv,smul_inv_smul₀ M0.ne']
  exact exactSet ▸ Km.image_of_continuousOn FC

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_auxiliary_unit_tangents_over_native_compact_are_compact