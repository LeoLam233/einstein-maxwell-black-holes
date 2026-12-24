import TOD6_HORIZON_GENERATOR_ACTUAL_CANONICAL_EXP_PHASE_R3

/-! C30R L2334–2360 in original physical phases. Once an actual
pair of oriented null normals is produced on the label section,
the exact stationary action on its normal exponential coordinates
is obtained by true geodesic isometry equivariance, not assumed. -/
namespace EMClassification
open Set Filter Function
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
variable {M S L:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

def originalCornerNormalPhase
    (b:L→M) (Lp Lm:L→SpaceTimeModel) (y:L) (A B:ℝ) : M×SpaceTimeModel :=
  (b y,A • Lp y+B • Lm y)

theorem ClassificationInput.actual_stationary_acts_on_same_corner_normal_exp
    (H:ClassificationInput (M:=M) (S:=S)) (t:ℝ)
    (b:L→M) (Lp Lm:L→SpaceTimeModel) (y z:L) (A B a:ℝ)
    (whereBase:H.flow.eval t (b y)=b z)
    (wherePlus:H.framePush t (b y) (Lp y)=a • Lp z)
    (whereMinus:H.framePush t (b y) (Lm y)=a⁻¹ • Lm z)
    (flight:∃ v,H.Flight 1 (originalCornerNormalPhase b Lp Lm y A B) v) :
    H.flow.eval t (H.actualExpBase (originalCornerNormalPhase b Lp Lm y A B))=
      H.actualExpBase (originalCornerNormalPhase b Lp Lm z (a*A) (a⁻¹*B)) := by
  let q := originalCornerNormalPhase b Lp Lm y A B
  let p := originalCornerNormalPhase b Lp Lm z (a*A) (a⁻¹*B)
  have eq : H.stationaryPhase t q=p := by
    apply Prod.ext
    · exact whereBase
    · change H.framePush t (b y) (A • Lp y+B • Lm y)=(a*A) • Lp z+(a⁻¹*B) • Lm z
      rw [map_add,map_smul,map_smul,wherePlus,whereMinus,smul_smul,smul_smul,
        mul_comm A a,mul_comm B a⁻¹]
  obtain ⟨v,hv⟩ := flight
  have read := H.stationaryPhase_flight t hv
  change H.Flight 1 (H.stationaryPhase t q) (H.stationaryPhase t v) at read
  rw [eq] at read
  change H.flow.eval t (H.actualExpBase q)=H.actualExpBase p
  unfold ClassificationInput.actualExpBase
  rw [H.actualExpPhase_eq_of_true_flight hv,H.actualExpPhase_eq_of_true_flight read]
  rfl

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actual_stationary_acts_on_same_corner_normal_exp
