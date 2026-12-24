import TOD6_HORIZON_NULL_RADICAL_R3
import TOD6_HORIZON_GENERATOR_ACTUAL_RADIAL_CURVATURE_JACOBI_LINE
open Set Filter Function Metric
open scoped Topology Manifold Matrix ContDiff BigOperators
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1450000
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]


/-- Retain the multiple, not just the annihilator: the transported
line and the defining radical then have the identical radial Jacobi
eigenvalue, even at a zero multiple. -/
theorem other_end_actual_lorentz_radical_retains_its_actual_multiple
    (B : ChartBilinear) (k X Y W : SpaceTimeModel)
    (h : LightScreen B k X Y) (hSym : ∀ a b, B a b = B b a)
    (hk : B k k = 0) {t : SpaceTimeModel} (ht : B k t ≠ 0)
    (hW : B k W = 0) (hWW : B W W = 0) : ∃ a:ℝ, W=a • k := by
  obtain ⟨n,hkn,hXn,hYn⟩ := h.transverse hSym ht
  have he := h.decompose hSym hk hkn hXn hYn W hW
  have hx : B X W = 0 ∧ B Y W = 0 := by
    have hh := congrArg (fun w => B w W) he
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hWW,hW,mul_zero,zero_add] at hh
    have h₁ := sq_nonneg (B X W)
    have h₂ := sq_nonneg (B Y W)
    constructor
    · by_contra hn
      have hp := sq_pos_of_ne_zero hn
      nlinarith only [hh,hp,h₂]
    · by_contra hn
      have hp := sq_pos_of_ne_zero hn
      nlinarith only [hh,hp,h₁]
  exact ⟨B n W,he.trans (by simp only [hx.1,hx.2,zero_smul,add_zero])⟩

theorem other_end_actual_original_chart_radial_curvature_transfers_with_the_identical_coefficient
    (G:Cov2) (x k K v:SpaceTimeModel) (d:ℝ)
    (hK:∃ a:ℝ,K=a • k) (hd:-chartR G x k v v=d • k) :
    -chartR G x K v v=d • K := by
  obtain ⟨a,rfl⟩ := hK
  have hh : chartR G x (a • k) v v=a • chartR G x k v v :=
    (chartR_first G x v v).map_smul a k
  rw [hh,←smul_neg,hd,smul_smul,smul_smul,mul_comm a d]

end
end EMClassification
#print axioms EMClassification.other_end_actual_lorentz_radical_retains_its_actual_multiple
#print axioms EMClassification.other_end_actual_original_chart_radial_curvature_transfers_with_the_identical_coefficient
