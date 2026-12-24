import DOC_ACTUAL_UNIT_SPHERE_LIFT_R2
import DOC_ACTUAL_FIXED_END_CYLINDER_R2
import DOC_ACTUAL_PATHCLASS_IS_COVERING
import DOC_ACTUAL_EXTERIOR_BASE_CHARTED

open Set Function Filter
open scoped Manifold Topology
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

namespace ClassificationInput

variable (H : ClassificationInput (M:=M) (S:=S)) {R : ℝ}

theorem actualSphereRadius_pos (hR : H.R < R) : 0 < R :=
  H.selectedEnd.R₀_pos.trans (H.beyond_original_radius.trans hR)

theorem actualSphereRadius_eq (hR : H.R < R) (a : ActualEndUnitSphere) :
    ‖R • a.val‖ = R := by
  rw [norm_smul,Real.norm_of_nonneg (H.actualSphereRadius_pos hR).le,
      norm_eq_of_mem_sphere a,mul_one]

noncomputable def actualSphereChart (hR : H.R < R) (a : ActualEndUnitSphere) : H.outside :=
  (H.actualTailCut ⟨R • a.val,by rw [H.actualSphereRadius_eq hR]; exact hR⟩).val

theorem actualSphereChart_val (hR : H.R < R) (a : ActualEndUnitSphere) :
    (H.actualSphereChart hR a).val = H.selectedEnd.ι (R • a.val) :=
  H.actualTailCut_val _

theorem actualSphereChart_continuous (hR : H.R < R) : Continuous (H.actualSphereChart hR) := by
  have hrad : Continuous (fun a : ActualEndUnitSphere => R • a.val) :=
    continuous_subtype_val.const_smul R
  have hι : Continuous (fun a : ActualEndUnitSphere => H.selectedEnd.ι (R • a.val)) :=
    H.selectedEnd.smooth.continuousOn.comp_continuous hrad
      (fun a => H.beyond_original_radius.trans (by rw [H.actualSphereRadius_eq hR]; exact hR))
  apply continuous_induced_rng.mpr
  have he : Subtype.val ∘ H.actualSphereChart hR =
      fun a : ActualEndUnitSphere => H.selectedEnd.ι (R • a.val) :=
    funext (H.actualSphereChart_val hR)
  exact he.symm ▸ hι

theorem actualSphereChart_injective (hR : H.R < R) : Injective (H.actualSphereChart hR) := by
  intro a b hab
  have ha (u : ActualEndUnitSphere) : H.selectedEnd.R₀ < ‖R • u.val‖ := by
    rw [H.actualSphereRadius_eq hR]
    exact H.beyond_original_radius.trans hR
  have hι : H.selectedEnd.ι (R • a.val) = H.selectedEnd.ι (R • b.val) :=
    (H.actualSphereChart_val hR a).symm.trans
      ((congrArg Subtype.val hab).trans (H.actualSphereChart_val hR b))
  have he : (⟨R • a.val,ha a⟩ : {u : SpaceModel // H.selectedEnd.R₀ < ‖u‖}) =
             ⟨R • b.val,ha b⟩ := H.selectedEnd.embedded.injective hι
  have hmul : R • a.val = R • b.val := congrArg Subtype.val he
  have h0 := congrArg (fun z : SpaceModel => R⁻¹ • z) hmul
  exact Subtype.ext (by simpa only [inv_smul_smul₀ (H.actualSphereRadius_pos hR).ne'] using h0)

theorem actualSphereChart_range (hR : H.R < R) :
    range (H.actualSphereChart hR) =
      (Subtype.val ⁻¹' (H.selectedEnd.ι '' {u : SpaceModel | ‖u‖ = R}) : Set H.outside) := by
  ext y
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨R • a.val,H.actualSphereRadius_eq hR a,(H.actualSphereChart_val hR a).symm⟩
  · rintro ⟨u,hu,he⟩
    have hp := H.actualSphereRadius_pos hR
    change ‖u‖ = R at hu
    have hn : ‖R⁻¹ • u‖ = 1 := by
      rw [norm_smul,norm_inv,Real.norm_of_nonneg hp.le,hu,inv_mul_cancel₀ hp.ne']
    let a : ActualEndUnitSphere := ⟨R⁻¹ • u,Metric.mem_sphere.mpr (by rw [dist_zero_right,hn])⟩
    refine ⟨a,Subtype.ext ?_⟩
    rw [H.actualSphereChart_val hR]
    change H.selectedEnd.ι (R • R⁻¹ • u) = y.val
    rw [smul_inv_smul₀ hp.ne',he]

/-- For the actual end sphere each chosen point of its fibre labels a full
continuous lift. Distinct labels give disjoint compact copies. -/
theorem actualSphere_lifts (x0 : H.outside) (hR : H.R < R) (a : ActualEndUnitSphere) :
    let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
    let p := actualPathClassProjection x0
    let I := {u : actualPathClassCover x0 // p u = H.actualSphereChart hR a}
    ∃ L : I → ActualEndUnitSphere → actualPathClassCover x0,
      (∀ i, Continuous (L i) ∧ p ∘ L i = H.actualSphereChart hR ∧ L i a = i.val ∧
        IsCompact (range (L i))) ∧
      Pairwise (fun i j => Disjoint (range (L i)) (range (L j))) ∧
      ∀ u : actualPathClassCover x0, (p u).val ∈
        H.selectedEnd.ι '' {x : SpaceModel | ‖x‖ = R} → ∃ i, u ∈ range (L i) := by
  classical
  let _ : ChartedSpace SpaceTimeModel H.outside := H.actualExterior_charted
  let _ : PathConnectedSpace H.outside := H.actualExterior_pathConnected
  let _ : TopologicalSpace (actualPathClassCover x0) := actualPathCoverTopology x0
  let p := actualPathClassProjection x0
  let f := H.actualSphereChart hR
  let I := {u : actualPathClassCover x0 // p u = f a}
  have hp : IsCoveringMap p := actualPathCoverProjection_isCoveringMap x0
  have hf : Continuous f := H.actualSphereChart_continuous hR
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
    norm_num
  let _ : PreconnectedSpace ActualEndUnitSphere :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere hr 0 1)
  let _ : CompactSpace ActualEndUnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  choose L hLc hLp hLa using fun i : I =>
    actualCover_unit_sphere_lift p hp f hf a i.val i.property
  refine ⟨L,fun i => ⟨hLc i,hLp i,hLa i,isCompact_range (hLc i)⟩,?_,?_⟩
  · intro i j hij
    have hne : L i a ≠ L j a := by
      rw [hLa,hLa]
      exact fun e => hij (Subtype.ext e)
    exact (actualCover_lifted_spheres_separate p hp f (H.actualSphereChart_injective hR)
      (L i) (L j) (hLc i) (hLc j) (hLp i) (hLp j) a hne).2.2
  · intro u hu
    have hpu : p u ∈ range f := by
      change p u ∈ range (H.actualSphereChart hR)
      rw [H.actualSphereChart_range hR]
      exact hu
    obtain ⟨b,hb⟩ := hpu
    obtain ⟨g,hg,hpg,hgu⟩ := actualCover_unit_sphere_lift p hp f hf b u hb.symm
    let i : I := ⟨g a,congrFun hpg a⟩
    have hgi : L i = g := hp.eq_of_comp_eq (hLc i) hg ((hLp i).trans hpg.symm) a (hLa i)
    exact ⟨i,b,by rw [hgi]; exact hgu⟩

end ClassificationInput
end EMClassification
#print axioms EMClassification.ClassificationInput.actualSphereRadius_pos
#print axioms EMClassification.ClassificationInput.actualSphereRadius_eq
#print axioms EMClassification.ClassificationInput.actualSphereChart_val
#print axioms EMClassification.ClassificationInput.actualSphereChart_continuous
#print axioms EMClassification.ClassificationInput.actualSphereChart_injective
#print axioms EMClassification.ClassificationInput.actualSphereChart_range
#print axioms EMClassification.ClassificationInput.actualSphere_lifts
