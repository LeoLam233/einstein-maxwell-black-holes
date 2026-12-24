import DOC_FAR_POLYGON_GEOMETRY_R2
import DOC_ACTUAL_TAIL_QUOTIENT_OPEN_R2
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic.Linarith

open Set
open scoped Manifold
namespace EMClassification

theorem actualFarSpatialTail_pathConnected (R : ℝ) (hR : 0 ≤ R) :
    IsPathConnected {u : SpaceModel | R < ‖u‖} := by
  let e : SpaceModel := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he : ‖e‖ = 1 := by
    simp only [e,PiLp.norm_single,Real.norm_eq_abs,abs_one]
  have ht : 0 ≤ R+1 := by linarith
  let a : SpaceModel := (R+1) • e
  have ha : R < ‖a‖ := by
    rw [show ‖a‖ = R+1 by rw [show a = (R+1) • e from rfl,norm_smul,he,
      Real.norm_eq_abs,abs_of_nonneg ht,mul_one]]
    linarith
  refine ⟨a,ha,?_⟩
  intro y hy
  obtain ⟨X,Z,Y,h⟩ := selectedFarSpatial_polygon R hR a y ha hy
  have hleg (u v : SpaceModel)
      (huv : ∀ t ∈ Icc (0 : ℝ) 1, R < ‖farAffineSegment u v t‖) :
      JoinedIn {q : SpaceModel | R < ‖q‖} u v := by
    let P : Path u v :=
      ⟨⟨fun t => farAffineSegment u v t.val,
         (actualFarAffineSegment_contMDiff u v).continuous.comp continuous_subtype_val⟩,
        by simp [farAffineSegment],by simp [farAffineSegment]⟩
    exact ⟨P,fun t => huv t.val t.property⟩
  exact (hleg a X (fun t ht => (h t ht).1)).trans
    ((hleg X Z (fun t ht => (h t ht).2.1)).trans
      ((hleg Z Y (fun t ht => (h t ht).2.2.1)).trans
        (hleg Y y (fun t ht => (h t ht).2.2.2))))

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.actualFarOrbitTail_pathConnected
    (H : ClassificationInput (M:=M) (S:=S)) {R : ℝ} (hR : H.R ≤ R) :
    IsPathConnected (H.actualTailQuotient '' {u : H.FarLabel | R < ‖u.val‖}) := by
  have hpos : 0 ≤ R :=
    (H.selectedEnd.R₀_pos.trans H.beyond_original_radius).le.trans hR
  have hp := (actualFarSpatialTail_pathConnected R hpos).preimage_coe
    (show {u : SpaceModel | R < ‖u‖} ⊆ {u | H.R < ‖u‖} from
      fun _ hu => hR.trans_lt hu)
  exact hp.image H.actualTailQuotient_openEmbedding.continuous

end EMClassification

#print axioms EMClassification.actualFarSpatialTail_pathConnected
#print axioms EMClassification.ClassificationInput.actualFarOrbitTail_pathConnected
